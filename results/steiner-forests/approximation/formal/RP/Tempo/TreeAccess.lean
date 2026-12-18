import RP.Tempo.TreeFold
namespace Tempo.Bin
open Cell
variable {α β : Type} [Form α] [Form β] {I J : Type}
    {x : I → Cell} {l : I → List α} {b : I → β} {f : I → α → β → β}

theorem Easy.iterate (hl : Easy x l) (hb : Easy x b)
    (hbound : Short x l b f) (step :
      ∀ {J : Type} {j : J → I} {y : J → Cell}, Pass x y j →
       ∀ (a : J → α) (t : J → β), Easy y a → Easy y t →
       (∀ i,∃ r,a i::r <:+ l (j i) ∧ t i=r.foldr (f (j i)) (b (j i))) →
       Easy y (fun i => f (j i) (a i) (t i))) :
    Easy x (fun i => (l i).foldr (f i) (b i)) := by
  apply hl.fold hb hbound
  let y := fun r : Round l => frameAt x b f r
  have h : Pass x y Round.i := Good.left
    (z:=fun r => node (enc r.a) (enc (sumAt b f r))) (Good.self _)
  have hs := Good.right (x:=y) (y:=fun r => x r.i)
    (z:=fun r => node (enc r.a) (enc (sumAt b f r))) (Good.self _)
  exact step h (fun r => r.a) (sumAt b f) hs.left hs.right
    fun r => ⟨r.t,r.valid,rfl⟩

omit [Form α] in
theorem Short.of_bound {n : I → ℕ} (hn : Small (scale x) n)
    (hh : ∀ i t,t <:+ l i → length (t.foldr (f i) (b i)) ≤ n i) :
    Short x l b f := by
  obtain ⟨k,hk⟩ := hn
  exact ⟨k,fun i t he => (hh i t he).trans (hk i)⟩

theorem Pass.from_sub (x : I → Cell) (p : I → Prop) :
    Pass x (fun i : Subtype p => x i) Subtype.val := Good.self ..

theorem Easy.restrict {v : I → α} (h : Easy x v) (p : I → Prop) :
    Easy (fun i : Subtype p => x i) (fun i => v i) := h.pull _

section
open scoped Classical
noncomputable def bit (p : Prop) : Bool := decide p
theorem bit_eq (p : Prop) [Decidable p] : decide p=bit p := by
  by_cases h : p <;> simp [bit,h]
def Knows (x : I → Cell) (p : I → Prop) := Easy x (fun i => bit (p i))
variable {p q : I → Prop} {u v : I → α}
namespace Knows
theorem out (h : Knows x p) : Easy x (fun i => bit (p i)) := h
theorem iff (h : Knows x p) (hh : ∀ i,p i ↔ q i) : Knows x q :=
  h.out.post fun _ => congrArg bit (propext (hh _))
theorem via (h : Knows x p) {y : J → Cell} {j : J → I} (r : Pass x y j) :
    Knows y (fun i => p (j i)) := h.out.via r
theorem cases (h : Knows x p)
    (a : Easy (fun i : Subtype p => x i) (fun i => u i))
    (b : Easy (fun i : Subtype (fun i => ¬p i) => x i) (fun i => u i)) :
    Easy x u :=
  Good.branch (z:=values u) h.out.get (p:=p) (fun _ => by simp [bit]) a b

theorem ite [DecidablePred p] (h : Knows x p) (a : Easy x u) (b : Easy x v) :
    Easy x (fun i => if p i then u i else v i) := by
  apply h.cases
  · exact (a.pull _).post fun i => (ite_eq_left i.property).symm
  · exact (b.pull _).post fun i => (ite_eq_right i.property).symm

theorem neg (h : Knows x p) : Knows x (fun i => ¬p i) :=
  (h.ite (Easy.const _ false) (Easy.const _ true)).post
    fun i => by by_cases he : p i <;> simp [bit,he]

theorem and (h : Knows x p) (g : Knows x q) : Knows x (fun i => p i ∧ q i) :=
  (h.ite g.out (Easy.const _ false)).post
    fun i => by by_cases he : p i <;> simp [bit,he]

theorem or (h : Knows x p) (g : Knows x q) : Knows x (fun i => p i ∨ q i) :=
  (h.ite (Easy.const _ true) g.out).post
    fun i => by by_cases he : p i <;> simp [bit,he]

theorem from_shape (h : Easy x u) (he : ∀ i, (enc (u i)).yes=true ↔ p i) :
    Knows x p := by
  apply Good.branch (p:=p) (z:=fun i => enc (bit (p i))) h.get he
  · exact (Good.fixed _ (node tip tip)).post fun i => by simp [bit,i.property]
  exact (Good.fixed _ tip).post fun i => by simp [bit,i.property]

end Knows

theorem Easy.bool {b : I → Bool} (h : Easy x b) : Knows x (fun i => b i=true) :=
  Knows.from_shape h (by simp)
theorem Easy.empty (h : Easy x l) : Knows x (fun i => l i=[]) := by
  have hh : Knows x (fun i => l i ≠ []) :=
    Knows.from_shape h (by intro i; cases l i <;> simp [yes])
  exact hh.neg.iff (by simp)
end

end Tempo.Bin

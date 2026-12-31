import BOne.MapBuild

/-! Active signed lookup, with a real memory load at every trie
edge. A key outside the constructed universe returns zero. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8500
namespace BOne.Dict
open Word3 Word3.Ram Word3.Trie BOne.Arrays
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N d S T : X → ℕ} {k : (x : X) → Fin (N x) → ℕ}
    {v : (x : X) → Fin (N x) → ℤ}

def memory (C : Context X) (B d : X → ℕ) {N : X → ℕ}
    (k : (x : X) → Fin (N x) → ℕ) (v : (x : X) → Fin (N x) → ℤ) : Context X where
  n := C.n
  first := C.first
  fence := C.fence
  ready x D y := C.ready x D y ∧ C.fence x ≤ B x ∧ B x+room N d x ≤ D.words ∧ indexed B d k v x y
  stable := by
    rintro x D m y ⟨a,b,c,e⟩ h
    refine ⟨C.stable a h,b,c,Present.move e ?_⟩
    intro i lo _
    exact h _ (.inr (b.trans ((Nat.le_add_right ..).trans lo)))

theorem forget (C : Context X) (B d : X → ℕ) {N : X → ℕ}
    (k : (x : X) → Fin (N x) → ℕ) (v : (x : X) → Fin (N x) → ℤ) :
    Embeds (memory C B d k v) C id := ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩

theorem free {A R : X → ℕ} (f : Fill.Free C A R) (lo : ∀ x, A x+R x ≤ B x) :
    Fill.Free (memory C B d k v) A R := by
  refine ⟨fun h => f.place h.1,?_⟩
  rintro x D m y ⟨a,b,c,e⟩ h
  refine ⟨f.keep a h,b,c,Present.move e ?_⟩
  intro i low _
  exact h _ (.inr ((lo x).trans ((Nat.le_add_right ..).trans low)))

def Lookup (C : Context X) (F : X → ℕ → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ {x : Y → ℕ}, NatFast E x → Ram.Fast E (fun y => F (π y) (x y))

theorem Lookup.pull {F : X → ℕ → ℤ} (h : Lookup C F) (e : Embeds E C π) :
    Lookup E (fun y => F (π y)) :=
  fun ⦃_ _ _⦄ i => h (e.chain i)

theorem Input.bounded (a : Input C d k v) :
    ∃ l, ∀ x i, (total (k x) (v x) i).natAbs ≤ (C.n x+2)^l := by
  obtain ⟨u,m⟩ := a.count.word
  obtain ⟨w,f⟩ := Resolve.local_word a.weights a.count
  refine ⟨u+w,fun x i => ?_⟩
  unfold total
  apply (Zero.sum_bound (C:=(C.n x+2)^w)
    (by intro j _;split;exact f x j;exact Nat.zero_le _)).trans
  rw [Finset.card_univ,Fintype.card_fin,pow_add]
  exact Nat.mul_le_mul_right _ (m x)

theorem Input.inside (a : Input C d k v) (hb : NatFast C B)
    (e : Embeds E (memory C B d k v) π) {x : Y → ℕ}
    (z : NatFast E x) (ok : ∀ y, x y < 2^d (π y)) :
    Ram.Fast E (fun y => total (k (π y)) (v (π y)) (x y)) := by
  have t := (forget C B d k v).chain e
  refine Trie.Model.read_table (F:=fun y => total (k (π y)) (v (π y)))
    (B:=base B N ∘ π) (t.nat (hb.add (head_fast a.count))) (a.depth.pull t)
    (t.bound a.count.word) z ?_ ok (fun _ => rfl) ?_
  · intro y D m r
    obtain ⟨_,lo,hi,h⟩ := e.ready r
    exact ⟨(e.fence y).le.trans (lo.trans (Nat.le_add_right ..)),
      (endpoint ..).le.trans hi,h⟩
  · obtain ⟨j,f⟩ := a.bounded
    exact ⟨j,fun y => by rw [t.n];exact f _ _⟩

theorem Input.read_all (a : Input C d k v) (hb : NatFast C B) :
    Lookup (memory C B d k v) (fun x => total (k x) (v x)) := by
  intro Y E π e i hi
  have t := (forget C B d k v).chain e
  let Q := fun y => i y < 2^d (π y)
  refine Ram.Fast.cases (P:=Q) (hi.lt (t.nat (a.depth.capacity 2))) ?_ ?_
  · have u := E.enter Q
    exact a.inside hb (e.chain u) (u.nat hi) fun y => y.property
  · apply (Ram.Fast.const _ 0).change
    intro y
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    intro g
    apply y.property
    change i y.1 < 2^d (π y.1)
    rw [←g];exact a.short _ j

end BOne.Dict

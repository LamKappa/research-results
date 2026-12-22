import RP.SF167.BandGlue
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band


variable {q : V → V → ℚ} {m n k : ℕ}

inductive Mesh (g : Net V E D) (N : Finset E) (q : V → V → ℚ) :
    Finset V → Finset V → ℕ → ℚ → Prop
  | stop {X : Finset V} : Mesh g N q X X 0 0
  | arc {X R : Finset V} {x y : V} {n : ℕ} {c : ℚ} (hx : x ∈ X) (route : g.walk N x y)
      (tail : Mesh g N q (insert y X) R n c) : Mesh g N q X R (n+1) (q x y + c)

theorem Mesh.contains (h : Mesh g N q X S n c) : X ⊆ S := by
  induction h with
  | stop => exact Subset.refl _
  | arc _ _ _ ih => exact (subset_insert _ _).trans ih

theorem Mesh.extra (h : Mesh g N q X S n c) (U : Finset V) :
    Mesh g N q (X ∪ U) (S ∪ U) n c := by
  induction h with
  | stop => exact .stop
  | @arc X R x y n c hx hw _ ih =>
    rw [insert_union] at ih
    exact .arc (mem_union_left _ hx) hw ih

theorem Mesh.append (h : Mesh g N q X S n c) (k : Mesh g N q S R m a) :
    Mesh g N q X R (n+m) (c+a) := by
  induction h with
  | stop => rw [Nat.zero_add,zero_add]; exact k
  | arc hx hw _ ih =>
    rw [Nat.add_right_comm,add_assoc (q _ _) _ _]
    exact .arc hx hw (ih k)

def Wire (g : Net V E D) (N : Finset E) (q : V → V → ℚ)
    (x : V) (S : Finset V) (n : ℕ) (c : ℚ) :=
  ∃ R, S ⊆ R ∧ ∃ m ≤ n, ∃ z ≤ c, Mesh g N q {x} R m z

theorem Wire.single (hw : g.walk N x y) :
    Wire g N q x {y} 1 (q x y) := by
  refine ⟨insert y {x},singleton_subset_iff.mpr (mem_insert_self _ _),
    1,le_rfl,q x y + 0,by simp,.arc (mem_singleton_self _) hw .stop⟩

theorem Wire.zero (g : Net V E D) (N : Finset E) (q : V → V → ℚ) (x : V) (S : Finset V)
    (hh : S ⊆ {x}) : Wire g N q x S 0 0 :=
  ⟨_,hh,0,le_rfl,0,le_rfl,.stop⟩

theorem Wire.relax (h : Wire g N q x S n a) (hs : T ⊆ S) (hm : n ≤ m) (hc : a ≤ c) :
    Wire g N q x T m c := by
  obtain ⟨R,hr,k,hk,s,h1,h2⟩ := h
  exact ⟨R,hs.trans hr,k,hk.trans hm,s,h1.trans hc,h2⟩

theorem Wire.splice (h : Wire g N q x S n a) (k : Wire g N q y T m c) (hy : y ∈ S) :
    Wire g N q x (S ∪ T) (n+m) (a+c) := by
  obtain ⟨R,hr,l,hl,s,hs,h1⟩ := h
  obtain ⟨B,hb,j,hj,t,ht,h2⟩ := k
  have he := h2.extra R
  rw [union_eq_right.mpr (singleton_subset_iff.mpr (hr hy)),union_comm B] at he
  exact ⟨R ∪ B,union_subset_union hr hb,l+j,Nat.add_le_add hl hj,s+t,add_le_add hs ht,h1.append he⟩

theorem Wire.both (h : Wire g N q x S n a) (k : Wire g N q x T m c) :
    Wire g N q x (S ∪ T) (n+m) (a+c) := by
  have hx : Wire g N q x (insert x S) n a := by
    obtain ⟨R,hr,l,hl,s,hs,h1⟩ := h
    exact ⟨R,insert_subset (h1.contains (mem_singleton_self _)) hr,l,hl,s,hs,h1⟩
  exact (hx.splice k (mem_insert_self _ _)).relax
    (union_subset_union (subset_insert _ _) (Subset.refl _)) le_rfl le_rfl

structure Table (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V) where
  toll : V → V → ℚ
  has : ∀ x y, g.walk N x y → Packed g N p L x {x,y} (toll x y)
  floor : ∀ x y, g.walk N x y → -peak p L ≤ toll x y

namespace Table
variable (d : Table g N p L)
def arc (b : ℚ) (x y : V) := d.toll x y + margin b

theorem nonneg (hb : peak p L ≤ b) (h : g.walk N x y) : 0 ≤ d.arc b x y := by
  unfold arc margin
  linarith only [hb,peak_nn p L,d.floor x y h]

variable [Fintype V]
theorem deploy (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b)
    (h : Mesh g N (d.arc b) X R n c) (ha : Packed g N p L x X a) :
    Hit g N p ∨ Packed g N p L x R (a+c) := by
  induction h generalizing a with
  | stop => exact Or.inr (ha.bump (by simp))
  | arc hx hw _ ih =>
    rcases ha.extend hp ((peak_nn p _).trans hb)
      (fun _ hv => (le_peak _ hv).trans hb) hx (d.has _ _ hw) with hit|h'
    · exact .inl hit
    · rw [← add_assoc]; exact ih h'

theorem readWire (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b)
    (h : Wire g N (d.arc b) x S n c) : Hit g N p ∨ Packed g N p L x S c := by
  obtain ⟨R,hr,k,_,t,ht,hm⟩ := h
  rcases d.deploy hp hb hm (Packed.self _ _ _ _ _) with hit|ha
  · exact .inl hit
  · exact .inr ((ha.sub hr).bump (by simpa using ht))
end Table

end Band
end
end R67.Net

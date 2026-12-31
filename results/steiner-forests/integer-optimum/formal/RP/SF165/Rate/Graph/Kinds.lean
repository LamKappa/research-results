import RP.SF165.Rate.Graph.Roles

namespace R65.Rate.Graph.Zone
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e i : E}
  {Z : Zone G h} {r : Bool} {S : Finset V}

structure Split (Z : Zone G h) (S : Finset V) : Prop where
  sub : S ⊆ Z.nodes
  left : Z.attached false S = Z.ports false
  right : Z.attached true S = ∅

def High (Z : Zone G h) (e : E) :=
  ∃ S : Finset V,Z.Split S ∧ (Z.along S).card = 3 ∧ e ∈ Z.along S

structure Isolated (Z : Zone G h) (r : Bool) (i : E) (S : Finset V) : Prop where
  sub : S ⊆ Z.nodes
  one : Z.Half r S i
  other : Z.attached (!r) S = ∅

def Usable (Z : Zone G h) (v : E → M) (W : Submodule Bit M) (p : Bool → E)
    (r : Bool) (i : E) := i ∈ Z.ports r ∧ (v i ∈ W ∨ p r = i)

def Eligible (Z : Zone G h) (v : E → M) (W : Submodule Bit M) (p : Bool → E) (e : E) :=
  Z.High e ∨ ∃ r i S,Z.Usable v W p r i ∧ Z.Isolated r i S ∧
    (Z.along S).card = 2 ∧ e ∈ Z.along S

theorem Isolated.label (hs : Z.Isolated r i S) (c : Code G v) :
    ∑ e ∈ Z.along S,v e = v i := by
  have he := accounts c hs.sub
  have hu := hs.one.2.2
  have hm := hs.other
  cases r <;> simp_all only [Bool.not_true,Bool.not_false,sum_empty,sum_singleton,
    zero_add,add_zero]

theorem Isolated.card_min (hs : Z.Isolated r i S) (c : Code G v) :
    2 ≤ (Z.along S).card :=
  if_port c hs.one.1 (hs.label c)

theorem Split.label (hs : Z.Split S) (c : Code G v) :
    ∑ e ∈ Z.along S,v e = v h := by
  rw [accounts c hs.sub,hs.left,hs.right,Z.port_sum c,sum_empty,add_zero]

theorem Split.min (hs : Z.Split S) (c : Code G v) :
    3 ≤ (Z.along S).card := if_H c (hs.label c)

theorem Split.left_mem (hs : Z.Split S) (hi : i ∈ Z.ports false) :
    Z.tip false i ∈ S := (mem_attached.mp (hs.left.symm ▸ hi)).2
theorem Split.right_out (hs : Z.Split S) (hi : i ∈ Z.ports true) :
    Z.tip true i ∉ S := by
  intro hn
  have h := mem_attached.mpr ⟨hi,hn⟩
  rw [hs.right] at h
  exact notMem_empty _ h

theorem Isolated.tip (hs : Z.Isolated r i S) {r' : Bool} {j : E}
    (hj : j ∈ Z.ports r') :
    Z.tip r' j ∈ S ↔ r'=r ∧ j=i := by
  by_cases he : r'=r
  · subst r'
    have ht := hs.one.2.2
    simpa only [mem_attached,hj,true_and,mem_singleton] using
      (show j ∈ Z.attached r S ↔ j ∈ ({i} : Finset E) by rw [ht])
  have he' : r' = !r := by cases r <;> cases r' <;> simp_all
  subst r'
  have hu : j ∉ Z.attached (!r) S := by rw [hs.other]; simp
  simp only [mem_attached,hj,true_and] at hu
  simp [he,hu]

end
end R65.Rate.Graph.Zone

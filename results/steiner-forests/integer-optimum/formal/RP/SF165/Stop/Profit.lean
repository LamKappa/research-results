import RP.SF165.Stop.Submod

/-! Stable-price deletion gains are supermodular. In particular two
deletions may overlap, and their total credit still survives union. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

omit [DecidableEq V] in
theorem modular (w : I → ℚ) (R T : Finset I) :
    (∑ i ∈ R ∪ T, w i) + (∑ i ∈ R ∩ T, w i) = (∑ i ∈ R, w i) + ∑ i ∈ T, w i :=
  sum_union_inter

theorem submodular (hn : Nested s E) (hr : R ⊆ E) (ht : T ⊆ E)
    (A : Finset V) (p : V → ℚ) :
    price s (R ∪ T) A p + price s (R ∩ T) A p ≤ price s R A p + price s T A p := by
  have aux (X : Finset I) (hx : X ⊆ E) :
      price s (X ∪ T) A p + price s (R ∩ T) A p ≤
      price s (X ∪ (R ∩ T)) A p + price s T A p := by
    induction X using Finset.induction_on with
    | empty => simp [add_comm]
    | @insert e X _ ih =>
      obtain ⟨he,hX⟩ := insert_subset_iff.mp hx
      have hsub : X ∪ (R ∩ T) ⊆ X ∪ T :=
        union_subset_union (Subset.refl _) inter_subset_right
      have hh := marginal hn (union_subset hX ht) hsub he A p
      rw [insert_union,insert_union]
      linarith only [hh,ih hX]
  have hh := aux R hr
  rwa [union_eq_left.mpr (inter_subset_left (s₁:=R) (s₂:=T))] at hh

def gain (s : I → Finset V) (A : Finset V) (p : V → ℚ) (w : I → ℚ) (R : Finset I) :=
  (∑ i ∈ R, w i) + peak p A - price s R A p

def Stable (s : I → Finset V) (E : Finset I) (A : Finset V) (p : V → ℚ) (w : I → ℚ) : Prop :=
  ∀ R ⊆ E, gain s A p w R ≤ 0

omit [DecidableEq V] [DecidableEq I] in
theorem no_gain (s : I → Finset V) (A : Finset V) (p : V → ℚ) (w : I → ℚ) :
    gain s A p w ∅ = 0 := by rw [gain,sum_empty,zero_add,empty,sub_self]

theorem supermodular (hn : Nested s E) (hr : R ⊆ E) (ht : T ⊆ E)
    (A : Finset V) (p : V → ℚ) (w : I → ℚ) :
    gain s A p w R + gain s A p w T ≤ gain s A p w (R ∪ T) + gain s A p w (R ∩ T) := by
  unfold gain
  linarith only [submodular hn hr ht A p,modular w R T]

theorem Stable.combine (h : Stable s E A p w) (hn : Nested s E)
    (hr : R ⊆ E) (ht : T ⊆ E) :
    gain s A p w R + gain s A p w T ≤ gain s A p w (R ∪ T) := by
  exact (supermodular hn hr ht _ _ _).trans (add_le_of_nonpos_right
    (h _ (inter_subset_left.trans hr)))

theorem Stable.aggregate (h : Stable s E A p w) (hn : Nested s E)
    (S : Finset V) (f : V → Finset I) (hf : ∀ v ∈ S, f v ⊆ E) :
    (∑ v ∈ S, gain s A p w (f v)) ≤ gain s A p w (S.biUnion f) := by
  induction S using Finset.induction_on with
  | empty => simp [no_gain]
  | @insert x S hx ih =>
    rw [sum_insert hx,biUnion_insert]
    have hS : ∀ y ∈ S, f y ⊆ E := fun y hy => hf y (mem_insert_of_mem hy)
    exact (add_le_add le_rfl (ih hS)).trans
      (h.combine hn (hf x (mem_insert_self _ _)) (biUnion_subset.mpr hS))

omit [DecidableEq V] [DecidableEq I] in
theorem gain_mono (hw : ∀ i ∈ R, w i ≤ c i) (s : I → Finset V) (A : Finset V) (p : V → ℚ) :
    gain s A p w R ≤ gain s A p c R :=
  sub_le_sub (add_le_add (sum_le_sum hw) le_rfl) le_rfl

end
end R65.Stop.Cut

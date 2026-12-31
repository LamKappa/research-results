import RP.SF165.Stop.Cheap

/-! Reprice all favorable deletions on the same comparison. A stable
cut and the optimal real-price deletion need not be disjoint. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

def loss (c w : I → ℚ) (E : Finset I) := (∑ i ∈ E, c i) - ∑ i ∈ E, w i

namespace Cheap
variable (h : Cheap s E A p c w K)
include h

omit [DecidableEq V] [DecidableEq I] in
theorem nn : 0 ≤ loss c w E :=
  sub_nonneg.mpr (sum_le_sum fun _ hi => (h.bounds _ hi).2)

omit [DecidableEq V] in
theorem same (hr : R ⊆ E) (hk : K ⊆ R) :
    gain s A p c R = loss c w E + gain s A p w R := by
  have he : ∑ i ∈ E \ R, w i = ∑ i ∈ E \ R, c i := by
    refine sum_congr rfl (fun i hi => h.full _ (mem_sdiff.mp hi).1 ?_)
    exact fun hk' => (mem_sdiff.mp hi).2 (hk hk')
  rw [sum_sdiff_eq_sub hr,sum_sdiff_eq_sub hr] at he
  unfold gain loss
  linarith only [he]

omit [DecidableEq V] in
theorem exact_loss : gain s A p c K = loss c w E := by
  rw [h.same h.sub (Subset.refl _),h.tight,add_zero]

theorem union (hn : Nested s E) (hr : R ⊆ E) :
    loss c w E + gain s A p w R ≤ gain s A p c (R ∪ K) := by
  rw [h.same (union_subset hr h.sub) subset_union_right]
  have he := h.safe.combine hn hr h.sub
  rw [h.tight,add_zero] at he
  exact add_le_add le_rfl he

omit [DecidableEq V] in
theorem best (hr : R ⊆ E) : gain s A p c R ≤ loss c w E := by
  have hh : (∑ i ∈ E \ R, w i) ≤ ∑ i ∈ E \ R, c i :=
    sum_le_sum fun _ hi => (h.bounds _ (mem_sdiff.mp hi).1).2
  rw [sum_sdiff_eq_sub hr,sum_sdiff_eq_sub hr] at hh
  have hl := h.safe R hr
  unfold gain at hl ⊢
  unfold loss
  linarith only [hh,hl]
end Cheap

end
end R65.Stop.Cut

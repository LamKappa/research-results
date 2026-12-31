import BOne.WidthShift

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 840000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Width
open OAI.LinearAlgebra.SpectralBooks Filter MeasureTheory ProbabilityTheory Finset

/-! An old, nonpositive horizontal mark does not change the
positive-part integral at a moving endpoint. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S U : Finset E}

theorem drop (S : Finset E) (v : E) {t : ℝ} (ht : 0 ≤ t) :
    shade (insert (-(t • v)) S) v = shade S v := by
  unfold shade
  rw [←integral_indicator (measurableSet_normalConeAtZero _),
    ←integral_indicator (measurableSet_normalConeAtZero _)]
  congr 1
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro u
  by_cases hv : 0 ≤ ⟪u,v⟫
  · have h : u ∈ normalConeAtZero (insert (-(t • v)) S) ↔ u ∈ normalConeAtZero S := by
      have he : ⟪u,-(t • v)⟫ ≤ 0 := by
        rw [inner_neg_right,real_inner_smul_right]
        exact neg_nonpos.mpr (mul_nonneg ht hv)
      simp only [normalConeAtZero,Set.mem_ofPred,Finset.forall_mem_insert,he,true_and]
    simp only [Set.indicator,h]
  simp [Set.indicator,max_eq_right (not_le.mp hv).le]

end BOne.Width

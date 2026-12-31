import BOne.WidthShift

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 840000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Width
open OAI.LinearAlgebra.SpectralBooks Filter MeasureTheory ProbabilityTheory Finset

/-! The expanding segment dominates the cost of every fixed finite
configuration up to an error going to zero. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S U : Finset E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem opposite_dist (x : E) : dist x (-x) = 2*‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add,←two_smul ℝ x,norm_smul,Real.norm_eq_abs,abs_of_pos two_pos]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem diagonal (x z : E) :
    dist z x^2 + dist (-x) z^2 = 2*‖x‖^2 + 2*‖z‖^2 := by
  rw [dist_comm (-x),dist_eq_norm,dist_eq_norm,sub_neg_eq_add,
    norm_sub_sq_real,norm_add_sq_real]
  ring

theorem small (x z : E) :
    ‖x‖ * marginal {x,-x} z ≤ ‖z‖^2 := by
  have he := three z x (-x)
  have hq := diagonal x z
  rw [marginal,pair,opposite_dist]
  rw [opposite_dist] at he
  linarith only [hq,congrArg (fun u => ‖x‖*u) he,
    sq_nonneg (dist z x-‖x‖),sq_nonneg (dist (-x) z-‖x‖),sq_nonneg ‖z‖]

theorem accumulated (x : E) (S : Finset E) :
    ‖x‖ * (price (insert x (insert (-x) S)) - 2*‖x‖) ≤ ∑ p ∈ S, ‖p‖^2 := by
  induction S using Finset.induction_on with
  | empty => simp [pair,opposite_dist]
  | @insert p S hp ih =>
    let V := insert x (insert (-x) S)
    have hs : ({x,-x} : Finset E) ⊆ V := by simp [V,insert_subset_iff]
    have hk := mul_le_mul_of_nonneg_left (dec (insert_nonempty _ _) hs p) (norm_nonneg x)
    have hq := hk.trans (small x p)
    have he : insert x (insert (-x) (insert p S)) = insert p V := by
      rw [insert_comm (-x) p,insert_comm x p]
    rw [he,sum_insert hp]
    change ‖x‖*(price V-2*‖x‖) ≤ _ at ih
    unfold marginal at hq
    linarith only [ih,hq]

theorem end_bound (h : 0 ∈ S) {e : E} (he : ‖e‖=1) {t : ℝ} (ht : 0 < t) :
    ticket S e t + ticket S (-e) t ≤ price S + 2*t + (∑ p ∈ S, ‖p‖^2)/t := by
  have ht' : ‖t • e‖=t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,he,mul_one]
  have h1 := accumulated (t • e) S
  rw [ht'] at h1
  rw [ticket,ticket,smul_neg,both h]
  linarith only [(le_div_iff₀' ht).mpr h1]

theorem ticket_cont (S : Finset E) (e : E) : Continuous (ticket S e) := by
  have hf : LipschitzWith 1 (fun z => price (insert z S)) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_sub_le_iff]
    exact ⟨reach S u v,(reach S v u).trans_eq (dist_comm _ _)⟩
  exact hf.continuous.comp (show Continuous (fun t : ℝ => t • e) by fun_prop)

end BOne.Width

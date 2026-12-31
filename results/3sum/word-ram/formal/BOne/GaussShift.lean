import BOne.GaussBand

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def push (w i : E) (x : ℝ) := i + (x*√(dim E)) • (-w)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem push_zero (w i : E) : push w i 0=i := by simp [push]

omit [MeasurableSpace E] [BorelSpace E] in
theorem push_score (w i : E) (x : ℝ) {g : E} (hg : g ≠ 0) :
    score (push w i x) g =
      rescale E g * (level i (ray g)+x*⟪ray g,w⟫) := by
  have he : score (push w i x) g = score i g+x*√(dim E)*⟪g,w⟫ := by
    simp only [push,score,inner_add_right,real_inner_smul_right,inner_neg_right]
    ring
  rw [he,level_exact i hg,mul_add]
  congr 1
  rw [rescale,ray,real_inner_smul_left]
  have hh := norm_pos_iff.mpr hg
  field_simp

def wobble (η u : ℝ) := η*(1+|u|)

omit [MeasurableSpace E] [BorelSpace E] in
theorem controlled (w i : E) (u : ℝ) {g : E} {η : ℝ} (hg : g ≠ 0)
    (hw : |⟪ray g,w⟫-1| < η) (hi : |level i (ray g)-level i w| < η) :
    |score (push w i u) g - rescale E g*(level i w+u)| ≤ rescale E g*wobble η u := by
  rw [push_score _ _ _ hg,←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ rescale E g by
    unfold rescale;positivity)]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ rescale E g by unfold rescale;positivity)
  rw [show level i (ray g)+u*⟪ray g,w⟫ - (level i w+u) =
    (level i (ray g)-level i w)+u*(⟪ray g,w⟫-1) by ring,wobble]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  linarith only [hi,mul_le_mul_of_nonneg_left hw.le (abs_nonneg u)]

theorem single_range {U : Type} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
    {w x r : ℝ} {b f : U → ℝ} (h : Band μ b f x r) (D : Mixture μ w b)
    (hf : Measurable f) :
    min (∫ u, tail (f u) ∂μ) (μ.real univ-(∫ u, tail (f u) ∂μ)) ≤
      μ.real univ * kernel w ((max 0 (|x|-r))^2) := by
  by_cases hx : 0 ≤ |x|-r
  · refine le_trans ?_ (h.bill D hf).2
    rcases le_total 0 x with h0|h0
    · refine (min_le_left ..).trans (integral_mono_ae (single_int hf) (bump_int hf) ?_)
      filter_upwards [h] with u hu
      rw [abs_of_nonneg h0] at hx
      exact tail_cap ((mul_nonneg (D.nn u) hx).trans (band_order hu).1)
    refine (min_le_right ..).trans ?_
    have he : μ.real univ - (∫ u, tail (f u) ∂μ) = ∫ u, tail (-f u) ∂μ := by
      rw [sub_eq_iff_eq_add',←integral_add (single_int hf) (single_int (f:=fun u => -f u) hf.neg)]
      simp [reflection]
    rw [he]
    apply integral_mono_ae (single_int (f:=fun u => -f u) hf.neg) (bump_int hf)
    filter_upwards [h] with u hu
    rw [abs_of_nonpos h0] at hx
    have ht := tail_cap (neg_nonneg.mpr ((band_order hu).2.trans
      (mul_nonpos_of_nonneg_of_nonpos (D.nn u) (by linarith))))
    rwa [neg_sq] at ht
  rw [max_eq_left (not_le.mp hx).le,zero_pow (by decide : 2 ≠ 0),kernel_zero,mul_one]
  refine (min_le_right ..).trans (sub_le_self _ ?_)
  exact integral_nonneg fun _ => (tail_bounds _).1

end BOne.Gauss

import BOne.GaussTerms

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Abstract mixture by a nonnegative scale with a specified Laplace
transform. This also covers the limiting, nonrandom scale one. -/
variable {U : Type} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {w : ℝ} {b : U → ℝ}

structure Mixture (μ : Measure U) (w : ℝ) (b : U → ℝ) : Prop where
  meas : Measurable b
  nn : ∀ x, 0 ≤ b x
  law : ∀ t : ℝ, 0 ≤ t → (∫ x, Real.exp (-t*(b x)^2/2) ∂μ) =
    μ.real univ * kernel w t

theorem amplified (k x y a : ℝ) :
    integrand 0 (k*x) (k*y) a = Real.exp (-radius a x y * k^2/2)/(2*π) := by
  rw [integrand,kernel_eq ⟨le_rfl,zero_le_one⟩ (radius_nn ..),radial,ite_eq_left rfl]
  unfold radius cut
  ring_nf

theorem Mixture.arc (D : Mixture μ w b) (x y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ u, sector 0 (b u*x) (b u*y) a ∂μ) = μ.real univ * sector w x y a := by
  let f := fun u : U => integrand 0 (b u*x) (b u*y)
  have hb := D.meas
  have hm : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f integrand radius cut
    fun_prop
  have hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc (0:ℝ) a))) :=
    (integrable_const ((2*π)⁻¹)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => integrand_le ..)
  simp only [sector,intervalIntegral.integral_of_le ha]
  rw [integral_integral_swap hi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [f,amplified,integral_div,D.law _ (radius_nn ..),integrand]
  ring

theorem Mixture.solo_pos (D : Mixture μ w b) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u, tail (b u*x) ∂μ) = μ.real univ * solo w x := by
  rw [solo,ite_eq_left hx,←D.arc x x pi_pos.le]
  apply integral_congr_ae
  filter_upwards with u
  have h := scalar_pair (b u*x) (b u*x) ⟨pi_pos.le,le_rfl⟩
  rw [←endpoint,pair_endpoint_zero _ _ (add_nonneg (mul_nonneg (D.nn u) hx)
    (mul_nonneg (D.nn u) hx)),zero_add,pair_endpoint_pi] at h
  exact h

@[fun_prop] theorem tail_meas {f : U → ℝ} (hf : Measurable f) :
    Measurable (fun x => tail (f x)) := tail_cont.measurable.comp hf

theorem single_int {f : U → ℝ} (hf : Measurable f) :
    Integrable (fun u => tail (f u)) μ :=
  bounded (tail_meas hf) (c:=1) (fun x => by
    rw [Real.norm_of_nonneg (tail_bounds _).1]; exact (tail_bounds _).2)

theorem Mixture.single (D : Mixture μ w b) (x : ℝ) :
    (∫ u, tail (b u*x) ∂μ) = μ.real univ * solo w x := by
  rcases le_total 0 x with h|h
  · exact D.solo_pos h
  have h₁ := D.solo_pos (neg_nonneg.mpr h)
  have h₂ : ∀ u, tail (b u*x) = 1-tail (b u*(-x)) := by
    intro u
    rw [mul_neg]
    linarith only [reflection (b u*x)]
  simp_rw [h₂]
  rw [integral_sub (integrable_const _) (single_int (D.meas.mul_const _)),h₁,
    integral_const,smul_eq_mul,←mul_sub,←reflected w x,add_sub_cancel_right]

end BOne.Gauss

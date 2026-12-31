import BOne.CellFamily

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Increase the first supplementary angle at the expense of
the second. The first weight is monotone along this line. -/
open Gauss Real Tilt
variable {δ ρ C ε : ℝ} {v : Profile}

theorem share_monotone {a b c u : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) π)
    (hb : b ∈ Set.Ioo (0:ℝ) π) (hc : c ∈ Set.Ioo (0:ℝ) π)
    (e : a+b+c=π) (hu : 0 ≤ u) (hw : a+u < π) (hv : 0 < b-u) :
    share a b c ≤ share (a+u) (b-u) c := by
  have h1 := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have h2 := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have h3 := sin_pos_of_pos_of_lt_pi hc.1 hc.2
  have h4 := sin_pos_of_pos_of_lt_pi (add_pos_of_pos_of_nonneg ha.1 hu) hw
  have h5 := sin_pos_of_pos_of_lt_pi hv (by linarith only [hb.2,hu])
  have h6 := sin_nonneg_of_nonneg_of_le_pi hu (by linarith only [hw,ha.1])
  have he : sin a ≤ sin (a+u)+sin u := by
    have hh := sin_add_le_sin_add_sin (show 0 ≤ sin (π-(a+u)) by rw [sin_pi_sub];exact h4.le) h6
    rwa [show π-(a+u)+u=π-a by ring,sin_pi_sub,sin_pi_sub] at hh
  have id : sin (a+u)*sin b - sin a*sin (b-u) = sin u*sin c := by
    rw [show c=π-(a+b) by linarith,sin_pi_sub,sin_add,sin_sub,sin_add];ring
  rw [share,share,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he h3.le,id]

theorem rate_mono {a b : ℝ} (he : 0 < ε) (ha : 0 < a) (h : a ≤ b) :
    rate ε b ≤ rate ε a := by
  unfold rate
  gcongr

theorem positive_variation {d x y z a b : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) π)
    (hb : b ∈ Set.Ioo (0:ℝ) π)
    (h : ∀ᶠ u : ℝ in 𝓝[>] 0,
      Gauss.sector d y z a+Gauss.sector d z x b ≤
      Gauss.sector d y z (a+u)+Gauss.sector d z x (b-u)) :
    integrand d z x b ≤ integrand d y z a := by
  have h1 : HasDerivAt (fun u => Gauss.sector d y z (a+u)) (integrand d y z a) 0 := by
    have hs : HasDerivAt (Gauss.sector d y z) (integrand d y z a) (a+0) := by
      rw [add_zero];exact angle_slope _ _ _ ha
    simpa only [Function.comp_def,mul_one] using! hs.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add a)
  have h2 : HasDerivAt (fun u => Gauss.sector d z x (b-u)) (-integrand d z x b) 0 := by
    have hs : HasDerivAt (Gauss.sector d z x) (integrand d z x b) (b-0) := by
      rw [sub_zero];exact angle_slope _ _ _ hb
    simpa only [Function.comp_def,mul_neg_one] using! hs.comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub b)
  have hh : 0 ≤ integrand d y z a + -integrand d z x b := by
    apply ge_of_tendsto (h1.add h2).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,h] with u hu hv
    have h0 : 0 < u := hu
    simp only [Pi.add_apply,zero_add,add_zero,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr h0.le) (sub_nonneg.mpr hv)
  linarith

end BOne.Cell

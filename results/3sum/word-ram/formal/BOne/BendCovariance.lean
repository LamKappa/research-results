import BOne.BendIneq

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! A pointwise comparison with the logarithmic slope at the
root mean square coordinate. It accounts for the covariance term
without a second integration. -/
variable {d p q k t T U a b x y ε : ℝ} {r m s : ℝ}
variable (w : Window p q T U)

def aspect (p q : ℝ) := |q|/p

include w

theorem Window.range (hm : 0 < m) (hu : m < T^2) : Range (aspect p q) m T := by
  refine ⟨div_nonneg (abs_nonneg _) w.hp.le,hm,hu,?_⟩
  rw [aspect,div_mul_eq_mul_div,div_lt_one w.hp]
  exact w.strict

theorem Window.radial (hs : 0 < s) (he : s ≤ t) (ht : t ≤ T) :
    rad p q t ≤ rad p q s := by
  have hp := w.hp
  have ht' := hs.trans_le he
  have h1 : |q| * (s*t) < p := by
    apply lt_of_le_of_lt _ w.strict
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (he.trans ht) ht ht'.le w.ht.le) (abs_nonneg _)
  have h2 : q^2 ≤ p^2/(s^2*t^2) := by
    rw [le_div_iff₀ (by positivity)]
    simpa only [mul_pow,sq_abs] using
      pow_le_pow_left₀ (by positivity) h1.le 2
  have h3 : rad p q s - rad p q t =
      (t^2-s^2)*(p^2/(s^2*t^2)-q^2) := by
    rw [rad,rad]
    field_simp
    ring
  exact sub_nonneg.mp (h3.symm ▸ mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ hs.le he 2)) (sub_nonneg.mpr h2))

theorem Window.slope (d : ℝ) (hs : 0 < s) (he : s ≤ t) (ht : t ≤ T) :
    M d p q t ≤ M d p q s :=
  slope_inc (in_trim _).1 (rad_nn ..) (w.radial hs he ht)

theorem Window.cov (d : ℝ) (hm : 0 < m) (hu : m < T^2) (ht : t ∈ Ioo (0:ℝ) T) :
    0 ≤ (M d p q t - M d p q (√m))*(m-t^2) := by
  have h0 := sqrt_pos.mpr hm
  have h1 := (sqrt_lt hm.le w.ht.le).mpr hu
  rcases le_total t (√m) with he|he
  · exact mul_nonneg (sub_nonneg.mpr (w.slope d ht.1 he h1.le))
      (sub_nonneg.mpr ((le_sqrt ht.1.le hm.le).mp he))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (w.slope d h0 he ht.2.le))
    (sub_nonpos.mpr ((sqrt_le_iff.mp he).2))

omit w in
theorem cost_signed (hp : 0 < p) (q m t : ℝ) :
    drift p q (q*m/p) t ^2 / (p^2+q^2*t^2) =
      (aspect p q)^2*(m-t^2)^2/(1+(aspect p q)^2*t^2) := by
  rw [drift,aspect,div_pow,sq_abs,div_mul_cancel₀ _ hp.ne']
  field_simp
  ring

omit w in
theorem tangent_sq (p q m : ℝ) : (q*m/p)^2 = (aspect p q)^2*m^2 := by
  rw [aspect,div_pow,div_pow,sq_abs,mul_pow]
  ring

end BOne.Bend

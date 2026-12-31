import BOne.ArcTangent

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Arc
open Filter Set Real Gauss

/-! Meeting angles of the arcs cut by two threshold lines, as
a function of reciprocal radius. -/
variable {d x y z a b c t R : ℝ}

def opening (x t : ℝ) := arccos (t*x)
def velocity (x t : ℝ) := -(1 / √(1-(t*x)^2)) * x
def meeting (x y t : ℝ) := gap (opening x t) (opening y t)

theorem cosine_inside (h : a ∈ Ioo (0:ℝ) π) : |cos a| < 1 := by
  have h1 := cos_lt_cos_of_nonneg_of_le_pi h.1.le le_rfl h.2
  have h2 := cos_lt_cos_of_nonneg_of_le_pi le_rfl h.2.le h.1
  rw [cos_pi] at h1
  rw [cos_zero] at h2
  exact abs_lt.mpr ⟨h1,h2⟩

theorem inside_angle (h : |t*x| < 1) : opening x t ∈ Ioo (0:ℝ) π :=
  ⟨arccos_pos.mpr (abs_lt.mp h).2,arccos_lt_pi.mpr (abs_lt.mp h).1⟩

theorem opening_cos (h : |t*x| < 1) : cos (opening x t)=t*x :=
  cos_arccos (abs_lt.mp h).1.le (abs_lt.mp h).2.le

theorem opening_deriv (h : |t*x| < 1) : HasDerivAt (opening x) (velocity x t) t := by
  have hh := hasDerivAt_arccos (abs_lt.mp h).1.ne' (abs_lt.mp h).2.ne
  simpa only [one_mul,Function.comp_def,velocity] using!
    hh.comp t ((hasDerivAt_id' t).mul_const x)

theorem opening_at (hr : 0 < R) (hx : x=R*cos a) (ha : a ∈ Ioo (0:ℝ) π) :
    opening x R⁻¹=a := by
  rw [opening,hx,inv_mul_cancel_left₀ hr.ne',arccos_cos ha.1.le ha.2.le]

theorem bounded_cut (hr : 0 < R) (hx : x=R*cos a) (ha : a ∈ Ioo (0:ℝ) π)
    (ht : t ∈ Ioc (0:ℝ) R⁻¹) : |t*x| < 1 := by
  rw [abs_mul,abs_of_pos ht.1,hx,abs_mul,abs_of_pos hr,←mul_assoc]
  have h : t*R ≤ 1 := (mul_le_mul_of_nonneg_right ht.2 hr.le).trans_eq (inv_mul_cancel₀ hr.ne')
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans_lt (cosine_inside ha)

theorem pair_gap (ht : 0 < t) (hx : |t*x| < 1) (hy : |t*y| < 1) (hs : 0 < x+y) :
    meeting x y t ∈ Ioo (0:ℝ) π := by
  have h1 := inside_angle hx
  have h2 := inside_angle hy
  have he : -(t*y) < t*x := by linarith only [mul_pos ht hs]
  have h := arccos_lt_arccos (by linarith only [(abs_lt.mp hy).2]) he (abs_lt.mp hx).2.le
  rw [arccos_neg] at h
  apply inside h1.1 h2.1
  unfold opening
  linarith

theorem meeting_deriv (hx : |t*x| < 1) (hy : |t*y| < 1) :
    HasDerivAt (meeting x y) (-(velocity x t+velocity y t)) t :=
  ((opening_deriv hx).add (opening_deriv hy)).const_sub π

theorem meeting_rad (ht : 0 < t) (hx : |t*x| < 1) (hy : |t*y| < 1) (hs : 0 < x+y) :
    radius (meeting x y t) x y=(t⁻¹)^2 := by
  have h1 : x=t⁻¹ * cos (opening x t) := by rw [opening_cos hx,inv_mul_cancel_left₀ ht.ne']
  have h2 : y=t⁻¹ * cos (opening y t) := by rw [opening_cos hy,inv_mul_cancel_left₀ ht.ne']
  exact common h1 h2 (pair_gap ht hx hy hs)

theorem meeting_cost (d : ℝ) (ht : 0 < t) (hx : |t*x| < 1) (hy : |t*y| < 1)
    (hs : 0 < x+y) :
    HasDerivAt (fun u => sector d x y (meeting x y u))
      (edge d t⁻¹ * (-(velocity x t+velocity y t))) t := by
  have h := (angle_slope d x y (pair_gap ht hx hy hs)).comp t (meeting_deriv hx hy)
  rwa [integrand,meeting_rad ht hx hy hs] at h

end BOne.Arc

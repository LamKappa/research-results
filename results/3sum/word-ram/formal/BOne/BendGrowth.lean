import BOne.BendCovariance

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Derivative of the angular density and the boundary term used
in the integrated square estimate. -/
variable {d p q k t T U a b x y ε : ℝ}

def speed (d p q t : ℝ) := growth (aspect p q) (M d p q t) t
def wall (d p q T t : ℝ) := (T-t)^2 / t * H d p q t
def wallSlope (d p q T t : ℝ) :=
  Z d p q t * (speed d p q t*(T-t)^2-(T^2-t^2))

theorem speed_eq (d q : ℝ) (hp : 0 < p) (ht : 0 < t) :
    speed d p q t = (1+3*trim d)* (p^2/t^2-q^2*t^2) / (1+trim d * rad p q t) := by
  have h1 : rad p q t*(1-(aspect p q)^2*t^4) =
      (p^2/t^2-q^2*t^2)*((1+t^2)*(1+(aspect p q)^2*t^2)) := by
    rw [rad,aspect,div_pow,sq_abs]
    field_simp
  have ha : 0 < (1+t^2)*(1+(aspect p q)^2*t^2) := by positivity
  unfold speed growth M Gauss.slope
  rw [div_eq_iff ha.ne',div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply congrArg (· / (1+trim d*rad p q t))
  linarith only [congrArg ((1+3*trim d) * ·) h1]

theorem rad_angular (p q : ℝ) (ht : 0 < t) :
    HasDerivAt (rad p q) (-2/t*(p^2/t^2-q^2*t^2)) t := by
  have h := (hasDerivAt_id' t).pow 2
  have h1 := (h.const_add 1).mul (((hasDerivAt_const t (p^2)).div h (pow_ne_zero 2 ht.ne')).add_const (q^2))
  convert! h1 using 1
  simp only [Pi.pow_apply,Pi.div_apply]
  field_simp
  ring

theorem H_derivative (d q : ℝ) (hp : 0 < p) (ht : 0 < t) :
    HasDerivAt (H d p q) (H d p q t * speed d p q t / t) t := by
  have h := (density_deriv (in_trim d).1 (rad_nn p q t)).comp t (rad_angular p q ht)
  convert! h using 1
  rw [speed_eq d q hp ht,H]
  have hd := pos_den d p q t
  field_simp

theorem wall_derivative (d q T : ℝ) (hp : 0 < p) (ht : 0 < t) :
    HasDerivAt (wall d p q T) (wallSlope d p q T t) t := by
  have h := (hasDerivAt_id' t)
  have h1 := ((((h.const_sub T).pow 2).div h ht.ne')).mul (H_derivative d q hp ht)
  convert! h1 using 1
  rw [wallSlope,Z]
  simp only [Pi.div_apply,Pi.pow_apply]
  field_simp
  ring

theorem wall_nonneg (d p q T : ℝ) (ht : 0 ≤ t) : 0 ≤ wall d p q T t :=
  mul_nonneg (div_nonneg (sq_nonneg _) ht) (Hpos ..).le

theorem wall_zero (d p q T : ℝ) : wall d p q T 0=0 := by simp [wall]
theorem wall_top (d p q T : ℝ) : wall d p q T T=0 := by simp [wall]

end BOne.Bend

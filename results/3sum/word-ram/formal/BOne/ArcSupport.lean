import BOne.ArcNearby

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Arc
open Filter Set Real Gauss

/-! The supporting inequality at a fixed old angle, even as the
trial's three angles and thresholds move. -/
variable {d x y z a b c t R : ℝ}

theorem diagonal (s x : ℝ) : radius s x x = x^2 * radius s 1 1 := by
  unfold radius cut
  ring

theorem solo_mono (hd : d ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (h : x ≤ y) :
    solo d y ≤ solo d x := by
  rw [solo,ite_eq_left (hx.trans h),solo,ite_eq_left hx,sector,sector]
  apply intervalIntegral.integral_mono pi_pos.le (angle_int ..) (angle_int ..)
  intro a
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply kernel_antitone hd (radius_nn ..)
  rw [diagonal,diagonal _ y]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (radius_nn ..)

theorem solo_decreasing (hd : d ∈ Icc (0:ℝ) 1) (h : x ≤ y) : solo d y ≤ solo d x := by
  rcases le_total 0 x with hx|hx
  · exact solo_mono hd hx h
  rcases le_total y 0 with hy|hy
  · linarith only [reflected d y,reflected d x,solo_mono hd (neg_nonneg.mpr hy) (neg_le_neg h)]
  have hu := solo_mono hd le_rfl hy
  have hv := solo_mono hd le_rfl (neg_nonneg.mpr hx)
  have hh := reflected d 0
  rw [neg_zero] at hh
  linarith only [hu,hv,hh,reflected d x]

theorem joint_sector (hd : d ∈ Icc (0:ℝ) 1) (hs : 0 < x+y) (a : ℝ) :
    jointTail d x y a=sector d x y a := by
  have ht := solo_decreasing hd (show -x ≤ y by linarith)
  rw [jointTail,max_eq_left (by linarith only [reflected d x,ht]),zero_add]

theorem Circle.form (q : Circle x y z a b c R) (hd : d ∈ Icc (0:ℝ) 1) :
    jointTail d y z a + jointTail d z x b + jointTail d x y c =
      2*sector d y z a + sector d x x (gap a a) := by
  rw [joint_sector hd q.yz,joint_sector hd q.zx,joint_sector hd q.xy,q.order]

theorem Circle.support (q : Circle x y z a b c R) (hd : d ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) (π/2)) (hw : 0 ≤ cos t+cos (b-c)) :
    jointTail d y z a + jointTail d z x b + jointTail d x y c ≤
      2*sector d y z t + sector d x x (gap t t) := by
  rw [q.form hd]
  exact two_support hd q.hx q.hy q.hz q.ha q.hb q.hc q.sum ht hw

end BOne.Arc

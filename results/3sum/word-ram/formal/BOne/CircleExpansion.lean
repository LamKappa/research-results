import BOne.CircleFormula

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! Exact second-order remainders, with no asymptotic error terms.
The velocity extends continuously to the central point. -/

def speed (a x y h : ℝ) :=
  (2*(x+a*y)+h)/(chord a (x+h) y + chord a x y)

def accel (a x y h : ℝ) := (1-speed a x y h ^ 2)/(2*chord a x y)
def tilt (a x y : ℝ) := 1+(x+a*y)/chord a x y
def tax (a x y h : ℝ) :=
  ((1+speed a x y h) - span a x y/x)^2/(x+h) + (1+speed a x y h)^2/y

variable {a x y h : ℝ}

theorem cpos (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) : 0 < chord a x y := by
  unfold chord
  positivity

theorem speed_cont (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    ContinuousAt (speed a x y) 0 := by
  have hc := cpos ha hx hy
  have he : chord a (x+0) y + chord a x y ≠ 0 := by rw [add_zero];positivity
  have hq : ContinuousAt (fun h => chord a (x+h) y+chord a x y) 0 := by
    unfold chord;fun_prop
  exact (continuousAt_const.add continuousAt_id).div hq he

theorem speed_zero (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    speed a x y 0 = (x+a*y)/chord a x y := by
  have := cpos ha hx hy
  rw [speed,add_zero,add_zero,←two_mul]
  field_simp

theorem speed_step (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) (hh : 0 < x+h) :
    chord a (x+h) y - chord a x y = h*speed a x y h := by
  rw [speed,←mul_div_assoc,eq_div_iff (add_pos (cpos ha hh hy) (cpos ha hx hy)).ne']
  have h0 : -1 ≤ a := by linarith
  linarith only [chord_sq h0 hx.le hy.le,chord_sq h0 hh.le hy.le]

theorem accel_step (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) (hh : 0 < x+h) :
    span a (x+h) y - span a x y = h*tilt a x y+h^2*accel a x y h := by
  have he := speed_step ha hx hy hh
  have hq := congrArg (fun r : ℝ => r^2) he
  have hd := cpos ha hx hy
  have h0 : -1 ≤ a := by linarith
  unfold span tilt accel
  field_simp
  linarith only [hq,chord_sq h0 hx.le hy.le,chord_sq h0 hh.le hy.le]

theorem delta_span (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) (hh : 0 < x+h) :
    span a (x+h) y - span a x y = h*(1+speed a x y h) := by
  unfold span
  linarith only [speed_step ha hx hy hh]

theorem accel_zero (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    accel a x y 0 = (1-a^2)*y^2/(2*chord a x y^3) := by
  have hc := cpos ha hx hy
  rw [accel,speed_zero ha hx hy]
  field_simp
  linarith only [chord_sq (show -1 ≤ a by linarith) hx.le hy.le]

theorem tax_cont (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) : ContinuousAt (tax a x y) 0 := by
  have hl := speed_cont ha hx hy
  unfold tax
  exact (((hl.const_add 1).sub_const _).pow 2 |>.div (continuousAt_const.add continuousAt_id)
    (by simpa using hx.ne')).add (((hl.const_add 1).pow 2).div_const _)

end BOne.Circle

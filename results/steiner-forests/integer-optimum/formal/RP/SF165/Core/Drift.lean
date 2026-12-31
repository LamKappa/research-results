import RP.SF165.Core.Numeric
import RP.SF165.Core.Telescope

namespace R65
open Cfg

/-- Price comparison (15), after pooling. Here D is the sum of
actual purchase drifts and T is the same integer comparison for both bounds. -/
def Procurement (Y T D : ℚ) (x : Exposure) :=
  p * (x.award + D) ≤ 2*u*(T-Y) + (ν+ζ)*T

theorem finishClock {Y T Z : ℚ} {x : Exposure} (hy : 0 ≤ Y)
    (hz : Clock.Evidence (2*Y) T Z x) :
    Z ≤ 2*μ*u*Y + (Clock.k'+Clock.err)*T + μ*p*x.award := by
  have cert := Clock.check
  have e := Clock.stopping cert hz
  obtain ⟨hG,hX,hp,ha,h₂,h₃⟩ := x.nonneg
  apply e.trans
  unfold Clock.aggregate Exposure.award Exposure.tracks
  have a1 := mul_le_mul_of_nonneg_right cert.y hy
  have a2 := mul_le_mul_of_nonneg_right cert.g hG
  have a3 := mul_le_mul_of_nonneg_right cert.x hX
  have a4 := mul_le_mul_of_nonneg_right cert.paid hp
  have a5 := mul_le_mul_of_nonneg_right cert.other ha
  have a6 := mul_le_mul_of_nonneg_right cert.two h₂
  have a7 := mul_le_mul_of_nonneg_right cert.many h₃
  rw [← pk] at a2
  linarith only [a1,a2,a3,a4,a5,a6,a7]

/-- This uses the exact clock powers, including the full discretization
allowance. No measured estimate is substituted for the price bound. -/
theorem uniform_drift {Y T Z D : ℚ} {x : Exposure} (hy : 0 ≤ Y) (ht : 0 ≤ T)
    (price : Procurement Y T D x) (stop : Clock.Evidence (2*Y) T Z x) :
    Z + weight*D ≤ (r-ν)*T := by
  unfold Procurement at price
  have hp := mul_le_mul_of_nonneg_left price μ_pos.le
  have he := mul_le_mul_of_nonneg_right Clock.check.total ht
  unfold weight
  linarith only [hp,finishClock hy stop,he]

end R65

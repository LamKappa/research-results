import BOne.CircleAngles
import BOne.CircleExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! Angular first variation at constant radii. -/
def height (a s t : ℝ) := s*t*sin a/chord (cos a) s t

variable {a b c m r s t : ℝ}

theorem dh (ha : Angle m a) (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun u => chord (cos u) s t) (-height a s t) a := by
  have hd := cpos ha.nonneg hs ht
  have he : s^2+t^2+2*cos a*s*t ≠ 0 := (Real.sqrt_pos.mp hd).ne'
  have hh := (((hasDerivAt_cos a).const_mul 2).mul_const s).mul_const t
  have hv := (hh.const_add (s^2+t^2)).sqrt he
  convert! hv using 1
  unfold height chord
  ring

theorem height_small (ha : Angle m a) (hm : 0 < m) (hs : 0 < s)
    (ht : 0 < t) : height a s t < t*sin a := by
  have h1 := cpos ha.nonneg hs ht
  have h2 : s < chord (cos a) s t := by
    apply (sq_lt_sq₀ hs.le h1.le).mp
    rw [chord_sq (by linarith only [ha.nonneg]) hs.le ht.le]
    linarith only [sq_pos_of_pos ht,show 0 ≤ 2*cos a*s*t by have := ha.nonneg;positivity]
  rw [height,div_lt_iff₀ h1]
  have hq := hm.trans_le ha.margin
  linarith only [mul_lt_mul_of_pos_right h2 (mul_pos ht hq)]

theorem height_pos (ha : Angle m a) (hm : 0 < m) (hs : 0 < s)
    (ht : 0 < t) : 0 < height a s t :=
  div_pos (mul_pos (mul_pos hs ht) (hm.trans_le ha.margin)) (cpos ha.nonneg hs ht)

theorem height_flip (a s t : ℝ) : height a s t = height a t s := by
  rw [height,height,flip _ s t,mul_comm s t]

theorem height_big {d : ℝ} (hd : 0 < d) (ha : Angle m a) (hs : d ≤ s) (ht : d ≤ t)
    (hm : s+t ≤ 1) (he : 1/2 ≤ sin a) :
    d^2/2 ≤ height a s t := by
  have hs' := hd.trans_le hs
  have ht' := hd.trans_le ht
  have hh := (chord_max (cos_le_one a) hs'.le ht'.le).trans hm
  rw [height,le_div_iff₀ (cpos ha.nonneg hs' ht')]
  have h1 : d^2 ≤ s*t := (sq d).le.trans (mul_le_mul hs ht hd.le hs'.le)
  linarith only [mul_le_of_le_one_right (show 0 ≤ d^2/2 by positivity) hh,
    mul_le_mul h1 he (by norm_num) (mul_nonneg hs'.le ht'.le)]

theorem cannot_right (hm : 0 < m) (hl : Legal m a b c)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hy : height a s t ≤ height b t r) (hz : height a s t ≤ height c r s) :
    a < π/2 := by
  refine hl.x.hi.lt_of_ne ?_
  intro he
  have hp := height_pos hl.x hm hs ht
  have hby := hy.trans_lt ((height_flip b t r).trans_lt (height_small hl.y hm hr ht))
  have hcz := hz.trans_lt (height_small hl.z hm hr hs)
  have h0 : sin b ^ 2 + sin c ^ 2 = 1 := by
    have q := hl.law
    rw [he,cos_pi_div_two,sin_pi_div_two] at q
    linarith only [q]
  have h1 := (sq_lt_sq₀ hp.le (hp.trans hby).le).mpr hby
  have h2 := (sq_lt_sq₀ hp.le (hp.trans hcz).le).mpr hcz
  have h3 : height a s t ^2 * (s^2+t^2) = s^2*t^2 := by
    rw [height,he,div_pow,chord_sq (show -1 ≤ cos (π/2) by rw [cos_pi_div_two];norm_num)
      hs.le ht.le,cos_pi_div_two,sin_pi_div_two]
    simp only [mul_zero,zero_mul,add_zero,mul_one,mul_pow]
    exact div_mul_cancel₀ _ (by positivity)
  linarith only [mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hs),
    mul_lt_mul_of_pos_right h2 (sq_pos_of_pos ht),h3,
    congrArg (fun x => s^2*t^2*x) h0]

end BOne.Circle

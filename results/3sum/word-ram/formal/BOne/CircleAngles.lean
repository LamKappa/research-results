import BOne.CircleFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! Only angles of an acute or right weight triangle are needed.
A positive lower cutoff on their sines is removed by the contact
test. It prevents zero weights from entering the compact domain. -/

structure Angle (m a : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ π/2
  margin : m ≤ sin a

structure Legal (m a b c : ℝ) : Prop where
  x : Angle m a
  y : Angle m b
  z : Angle m c
  sum : a+b+c=π

structure OpenAngle (m a : ℝ) : Prop where
  lo : 0 < a
  hi : a < π/2
  margin : m < sin a

variable {a b c m : ℝ}

theorem Angle.nonneg (h : Angle m a) : 0 ≤ cos a :=
  cos_nonneg_of_mem_Icc ⟨by linarith only [h.lo,pi_pos],h.hi⟩

theorem Angle.pos (h : Angle m a) (hm : 0 < m) : 0 < a := by
  refine h.lo.lt_of_ne ?_
  rintro rfl
  exact hm.not_ge (h.margin.trans_eq sin_zero)

theorem Angle.lt (h : Angle m a) (hm : 0 < m) : cos a < 1 :=
  (cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h.hi (h.pos hm)).trans_eq cos_zero

theorem OpenAngle.valid (h : OpenAngle m a) : Angle m a := ⟨h.lo.le,h.hi.le,h.margin.le⟩

theorem OpenAngle.inside (h : OpenAngle m a) : ∀ᶠ t in 𝓝 a, Angle m t := by
  filter_upwards [lt_mem_nhds h.lo,gt_mem_nhds h.hi,
    continuous_sin.continuousAt.eventually (lt_mem_nhds h.margin)]
    with t ht ht' hs using ⟨ht.le,ht'.le,hs.le⟩

theorem OpenAngle.cospos (h : OpenAngle m a) : 0 < cos a :=
  cos_pos_of_mem_Ioo ⟨by linarith only [h.lo,pi_pos],h.hi⟩

theorem Legal.cycle (h : Legal m a b c) : Legal m b c a :=
  ⟨h.y,h.z,h.x,by linarith only [h.sum]⟩

theorem Legal.swap (h : Legal m a b c) : Legal m a c b :=
  ⟨h.x,h.z,h.y,by linarith only [h.sum]⟩

theorem Legal.cosine (h : Legal m a b c) :
    cos a = sin b*sin c-cos b*cos c := by
  rw [show a=π-(b+c) by linarith only [h.sum],cos_pi_sub,cos_add]
  ring

theorem Legal.sine (h : Legal m a b c) :
    sin a = sin b*cos c+cos b*sin c := by
  rw [show a=π-(b+c) by linarith only [h.sum],sin_pi_sub,sin_add]

theorem Legal.law (h : Legal m a b c) :
    sin b ^ 2+sin c ^ 2-sin a ^ 2=2*sin b*sin c*cos a := by
  rw [h.cosine,h.sine]
  linear_combination -sin b^2 * sin_sq_add_cos_sq c - sin c^2 * sin_sq_add_cos_sq b

theorem Legal.gram (h : Legal m a b c) :
    cos a^2+cos b^2+cos c^2+2*cos a*cos b*cos c=1 := by
  rw [h.cosine]
  linear_combination sin c^2 * sin_sq_add_cos_sq b + sin_sq_add_cos_sq c -
    cos b^2 * sin_sq_add_cos_sq c

theorem Legal.total (h : Legal m a b c) :
    2 ≤ sin a^2+sin b^2+sin c^2 := by
  have hn := mul_nonneg (mul_nonneg h.x.nonneg h.y.nonneg) h.z.nonneg
  linarith only [h.gram,hn,sin_sq_add_cos_sq a,sin_sq_add_cos_sq b,sin_sq_add_cos_sq c]

theorem plane (a b c : ℝ) (h : a+b+c=π) :
    sin a = sin b*cos c+cos b*sin c := by
  rw [show a=π-(b+c) by linarith only [h],sin_pi_sub,sin_add]

end BOne.Circle

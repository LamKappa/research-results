import BOne.GaussSector
import BOne.GaussReflection

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

def solo (w x : ℝ) := if 0 ≤ x then sector w x x π else 1-sector w (-x) (-x) π
def jointTail (w x y a : ℝ) := max 0 (solo w x+solo w y-1) + sector w x y a

theorem scalar_pair (x y : ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) π) :
    jointProb a x y = max 0 (tail x+tail y-1)+sector 0 x y a := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1
    (joint_angle x y).continuousOn (f':=integrand 0 x y)
    (fun t ht => show HasDerivAt _ _ _ from by
      rw [integrand,kernel_eq ⟨le_rfl,zero_le_one⟩ (radius_nn ..),radial,ite_eq_left rfl]
      exact pair_deriv ⟨ht.1,ht.2.trans_le ha.2⟩ x y)
    (angle_int 0 x y 0 a)
  rw [endpoint] at h
  rw [sector,h]
  ring

theorem kernel_zero (w : ℝ) : kernel w 0=1 := by rw [kernel,max_self,radial_zero]
theorem arc_origin (w a : ℝ) : sector w 0 0 a=a/(2*π) := by
  have he : integrand w 0 0 = fun _ => 1/(2*π) := by
    funext x
    simp only [integrand,radius,cut,mul_zero,zero_add,zero_div,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,kernel_zero]
  rw [sector,he,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem half (w : ℝ) : sector w 0 0 π=1/2 := by
  rw [arc_origin]
  field_simp

theorem reflected (w x : ℝ) : solo w x + solo w (-x) = 1 := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [solo,ite_eq_right h.not_ge,solo,ite_eq_left (neg_nonneg.mpr h.le)]
    ring
  · rw [h,neg_zero,solo,ite_eq_left le_rfl,half]
    ring
  rw [solo,ite_eq_left h.le,solo,ite_eq_right (neg_neg_of_pos h).not_ge,neg_neg]
  ring

theorem solo_cont {U : Type*} [TopologicalSpace U] [FirstCountableTopology U]
    {w x : U → ℝ} (hw : Continuous w) (hx : Continuous x) :
    Continuous (fun u => solo (w u) (x u)) := by
  exact (sector_cont hw hx hx continuous_const).if_le
    (continuous_const.sub (sector_cont hw hx.neg hx.neg continuous_const))
    continuous_const hx (fun u hu => by
      have hh : 0=x u := hu
      simp only [←hh,neg_zero,half]
      norm_num)

theorem jointTail_cont {U : Type*} [TopologicalSpace U] [FirstCountableTopology U]
    {w x y a : U → ℝ} (hw : Continuous w) (hx : Continuous x) (hy : Continuous y)
    (ha : Continuous a) :
    Continuous (fun u => jointTail (w u) (x u) (y u) (a u)) :=
  (continuous_const.max (((solo_cont hw hx).add (solo_cont hw hy)).sub continuous_const)).add
    (sector_cont hw hx hy ha)

theorem joint_lip (w x y a b : ℝ) :
    |jointTail w x y b-jointTail w x y a| ≤ (2*π)⁻¹ * |b-a| := by
  rw [jointTail,jointTail,add_sub_add_left_eq_sub]
  exact sector_lip ..

end BOne.Gauss

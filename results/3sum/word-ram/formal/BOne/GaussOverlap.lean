import BOne.GaussMarginal
import BOne.GaussIntegral

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Exact scalar formula for two marks. The supplementary angle
ranges over the entire closed interval, even at tied scores. -/
variable {a : ℝ}

theorem pivot (ha : a ∈ Ioo (0:ℝ) π) (x y : ℝ) :
    jointProb a x y = ∫ r in Ioi x, joint a y r := by
  let f (z : ℝ × ℝ) := hit z.1 x * hit (z.1*(-cos a)+z.2*sin a) y
  have hi : Integrable f (γ.prod γ) := by
    apply bounded (by unfold f;fun_prop) (c:=1)
    intro z
    unfold f
    rw [norm_mul]
    exact (mul_le_mul (hit_est _ _) (hit_est _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e : jointProb a x y=∫ z, f z ∂γ.prod γ := by
    rw [jointProb,integrate]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [fstAxis,dir,formula,mul_one,mul_zero,add_zero]
    rfl
  have hs := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have ev (r : ℝ) : (∫ t, f (r,t) ∂γ) = hit r x * tail (cut a y r) := by
    rw [tail,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [f,hit,cut,div_lt_iff₀ hs]
    simp only [show y < r*(-cos a)+t*sin a ↔ y+cos a*r<t*sin a by constructor <;>intro h <;>linarith]
  rw [e,integral_prod _ hi]
  simp_rw [ev]
  rw [show γ=_ from real,integral_gaussianReal_eq_integral_smul (by norm_num),
    ←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with r
  simp [indicator,hit,pdf,joint,mul_ite,ite_mul]

theorem pair_deriv (ha : a ∈ Ioo (0:ℝ) π) (x y : ℝ) :
    HasDerivAt (fun u => jointProb u x y) (Real.exp (-radius a x y/2)/(2*π)) a := by
  refine (density_angle ha x y).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu using pivot hu x y

theorem pair_endpoint_zero (x y : ℝ) (h : 0 ≤ x+y) :
    jointProb 0 x y=0 := by
  have e (z : P2) : hit ⟪z,fstAxis⟫ x * hit ⟪z,dir 0⟫ y=0 := by
    simp only [fstAxis,dir,formula,cos_zero,sin_zero,mul_one,mul_neg,mul_zero,add_zero,hit]
    split_ifs <;> norm_num
    linarith
  simp only [jointProb,e,integral_zero]

theorem pair_endpoint_pi (x : ℝ) : jointProb π x x = tail x := by
  have he : dir π=fstAxis := by simp [dir,fstAxis]
  have h (z a : ℝ) : hit z a * hit z a = hit z a := by unfold hit;split <;>simp
  unfold jointProb
  simp only [he,h]
  exact marginal unit0 x

end BOne.Gauss

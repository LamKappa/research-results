import BOne.GaussOverlap

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

theorem hit_int (t : ℝ) : Integrable (fun x => hit x t) γ :=
  bounded (by fun_prop) (fun x => hit_est x t)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem hit_score (u : E) (t : ℝ) : Integrable (fun x => hit ⟪x,u⟫ t) (stdGaussian E) :=
  bounded (by fun_prop) (fun x => hit_est _ _)

theorem joint_score (u v : E) (x y : ℝ) :
    Integrable (fun z => hit ⟪z,u⟫ x * hit ⟪z,v⟫ y) (stdGaussian E) := by
  apply bounded (by fun_prop) (c:=1)
  intro z
  rw [norm_mul]
  exact (mul_le_mul (hit_est _ _) (hit_est _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem negate : dir 0 = -fstAxis := by
  apply ofLp_injective 2
  simp [dir,fstAxis,point]

theorem reflection (x : ℝ) : tail x + tail (-x) = 1 := by
  have hy := no_level fstAxis (norm_ne_zero_iff.mp (unit0.trans_ne one_ne_zero)) x
  rw [←marginal unit0,←marginal (unit 0),←integral_add (hit_score ..) (hit_score ..)]
  have he : ∀ᵐ z ∂stdGaussian P2,
      hit ⟪z,fstAxis⟫ x + hit ⟪z,dir 0⟫ (-x) = (1:ℝ) := by
    filter_upwards [hy] with z hz
    rw [negate,inner_neg_right]
    unfold hit
    split_ifs <;> first | (exfalso;apply hz;linarith) | ring
  simpa using integral_congr_ae he

theorem tail_anti {x y : ℝ} (h : x ≤ y) : tail y ≤ tail x :=
  integral_mono (hit_int _) (hit_int _) (fun _ => hit_le h)

theorem endpoint (x y : ℝ) : jointProb 0 x y = max 0 (tail x + tail y - 1) := by
  rcases le_total 0 (x+y) with h|h
  · rw [pair_endpoint_zero _ _ h,max_eq_left]
    linarith only [reflection x,tail_anti (by linarith : -x ≤ y)]
  have he : 0 ≤ tail x + tail y - 1 := by
    linarith only [reflection x,tail_anti (by linarith : y ≤ -x)]
  rw [max_eq_right he,←marginal unit0 x,←marginal (unit 0) y]
  have hz := no_level fstAxis (norm_ne_zero_iff.mp (unit0.trans_ne one_ne_zero)) x
  have h1 : ∀ᵐ z ∂stdGaussian P2,
      hit ⟪z,fstAxis⟫ x * hit ⟪z,dir 0⟫ y =
        hit ⟪z,fstAxis⟫ x + hit ⟪z,dir 0⟫ y - 1 := by
    filter_upwards [hz] with z hs
    rw [negate,inner_neg_right]
    unfold hit
    split_ifs <;> first | (exfalso;apply hs;linarith) | ring
  unfold jointProb
  rw [integral_congr_ae h1,integral_sub ((hit_score ..).fun_add (hit_score ..)) (integrable_const _),
    integral_add (hit_score ..) (hit_score ..)]
  simp

theorem tail_cap {x : ℝ} (hx : 0 ≤ x) : tail x ≤ Real.exp (-x^2/2) := by
  have he : (∫ t, Real.exp (x*t) ∂γ) = Real.exp (x^2/2) := by
    rw [show γ=_ from real]
    simpa only [mgf,id_eq,zero_mul,NNReal.coe_one,one_mul,zero_add] using
      congrFun (mgf_id_gaussianReal (μ:=0) (v:=1)) x
  have hm : Integrable (fun t => Real.exp (x*t)) γ := by
    rw [show γ=_ from real]
    exact integrable_exp_mul_gaussianReal _
  have hs : tail x * Real.exp (x^2) ≤ Real.exp (x^2/2) := by
    rw [←he,tail,←integral_mul_const]
    apply integral_mono ((hit_int _).mul_const _) hm
    intro t
    dsimp only
    unfold hit
    split
    · rw [one_mul]
      exact Real.exp_le_exp.mpr (by rw [sq];exact mul_le_mul_of_nonneg_left ‹x < t›.le hx)
    rw [zero_mul]
    exact (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ (Real.exp_pos (x^2))
  rw [←Real.exp_add,show -x^2/2+x^2=x^2/2 by ring]
  exact hs

end BOne.Gauss

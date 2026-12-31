import BOne.GaussBias

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! A fresh independent Gaussian line. The original bias and all
old sign conditions depend only on the first projection. -/
abbrev Aug (E : Type) := WithLp 2 (E × ℝ)
def extend {E : Type} (i : E) (a : ℝ) : Aug E := toLp 2 (i,a)
def ground {E : Type} (i : E) : Aug E := extend i 0
def wall {E : Type} (N : Finset E) := N.image ground

open OAI.LinearAlgebra.SpectralBooks
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Finset E) (e : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem extend_dot (u v : E) (r s : ℝ) :
    ⟪extend u r,extend v s⟫ = ⟪u,v⟫+r*s := by
  simp [extend,prod_inner_apply,mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem ground_norm (u : E) : ‖ground u‖=‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [ground,extend]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cone_extend (g : E) (s : ℝ) :
    cone (wall N) (ground e) (extend g s) = cone N e g := by
  simp [cone,Set.indicator,normalConeAtZero,wall,ground,extend]

theorem augmented (f : Aug E → ℝ) (hm : Measurable f) {R : ℝ} (hh : ∀ x, ‖f x‖ ≤ R) :
    (∫ u, f u ∂bias (wall N) (ground e)) =
      ∫ g, ∫ t, f (extend g t) ∂γ ∂bias N e := by
  let F := fun z : E × ℝ => f (toLp 2 z)
  have hf : Measurable F := hm.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable
  have hi := ((cone_int N e).comp_fst γ).mul_bdd hf.aestronglyMeasurable
    (Eventually.of_forall fun z => hh (toLp 2 z))
  rw [bias_eval,integrate,bias_eval]
  refine Eq.trans ?_ ((integral_prod _ hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    exact congrArg (· * F z) (cone_extend N e z.1 z.2)
  simp only [integral_const_mul]
  rfl

theorem same_mass :
    (bias (wall N) (ground e)).real univ = (bias N e).real univ := by
  simpa using augmented N e (fun _ => 1) measurable_const (R:=1) (by simp)

end BOne.Gauss

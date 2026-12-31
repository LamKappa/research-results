import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Product, scalar and half-space laws for the standard Gaussian. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem product :
    ((stdGaussian E).prod (stdGaussian F)).map (toLp 2) = stdGaussian (WithLp 2 (E × F)) := by
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_prod,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,
    ←Complex.exp_add]
  congr 1
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_pow,prod_norm_sq_eq_of_L2 u,
    Complex.ofReal_add]
  change -((↑(‖u.fst‖^2:ℝ)):ℂ) / 2 + -((↑(‖u.snd‖^2:ℝ)):ℂ)/2 = _
  ring

theorem real : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_stdGaussian,charFun_gaussianReal,Real.norm_eq_abs,←Complex.ofReal_pow,
    sq_abs,Complex.ofReal_pow]
  simp [neg_div]

theorem inner_law (e : E) :
    (stdGaussian E).map (fun x => ⟪x,e⟫) = gaussianReal 0 (‖e‖₊^2) := by
  let L := innerSL ℝ e
  have he : (fun x => ⟪x,e⟫) = (L : E → ℝ) := by ext; simp [L,real_inner_comm e]
  rw [he,IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  simp [L,Real.toNNReal_of_nonneg (sq_nonneg ‖e‖)]
  congr 1

theorem projection (e : E) (he : ‖e‖=1) :
    (stdGaussian E).map (fun x => ⟪x,e⟫) = stdGaussian ℝ := by
  rw [inner_law,real,show ‖e‖₊=1 by ext;simpa using he,one_pow]

theorem no_level (e : E) (he : e≠0) (a : ℝ) :
    ∀ᵐ x ∂stdGaussian E, ⟪x,e⟫ ≠ a := by
  have hm : Measurable (fun x => ⟪x,e⟫) := by fun_prop
  have hp : ‖e‖₊^2 ≠ 0 := pow_ne_zero _ (nnnorm_ne_zero_iff.mpr he)
  have := nullSingletonClass_gaussianReal (μ:=0) hp
  have h : ∀ᵐ y ∂(stdGaussian E).map (fun x => ⟪x,e⟫), y ≠ a := by
    rw [inner_law,ae_iff]
    simp
  exact ae_of_ae_map hm.aemeasurable h

theorem integrate (f : WithLp 2 (E × F) → ℝ) :
    (∫ u, f u ∂stdGaussian _) =
      ∫ z, f (toLp 2 z) ∂(stdGaussian E).prod (stdGaussian F) := by
  rw [←product,←MeasurableEquiv.coe_toLp,integral_map_equiv]

end BOne.Gauss

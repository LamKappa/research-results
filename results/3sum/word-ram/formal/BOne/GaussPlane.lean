import BOne.GaussTail

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! The law of two projected scores is determined by their Gram
matrix, including coincident and opposite directions. -/
abbrev P2 := WithLp 2 (ℝ × ℝ)
def point (x y : ℝ) : P2 := toLp 2 (x,y)
def fstAxis := point 1 0
def dir (a : ℝ) := point (-Real.cos a) (Real.sin a)

theorem formula (x a : ℝ) (u : P2) : ⟪u,point x a⟫ = u.fst*x + u.snd*a := by
  simp [point,prod_inner_apply,mul_comm]

theorem unit0 : ‖fstAxis‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [fstAxis,point]

theorem unit (a : ℝ) : ‖dir a‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,dir,formula]
  change (-cos a)*(-cos a)+sin a*sin a=1^2
  linarith only [sin_sq_add_cos_sq a]

theorem pair_dot (a : ℝ) : ⟪fstAxis,dir a⟫= -Real.cos a := by
  rw [dir,formula]
  change 1*(-cos a)+0*sin a=_
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def pair (x y : E) (u : E) : P2 := point ⟪u,x⟫ ⟪u,y⟫
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem linear_pair (x y u : E) (v : P2) :
    ⟪pair x y u,v⟫ = ⟪u,v.fst • x + v.snd • y⟫ := by
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm v _,
    pair,formula]
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem continuous_pair (x y : E) : Continuous (pair x y) := by
  unfold pair point
  fun_prop

theorem law (x y : E) (v : P2) :
    charFun ((stdGaussian E).map (pair x y)) v = charFun (stdGaussian E) (v.fst • x + v.snd • y) := by
  rw [charFun_apply,integral_map (continuous_pair _ _).measurable.aemeasurable
    (by fun_prop),charFun_apply]
  simp only [linear_pair]

theorem twins {x y : E} {a : ℝ} (hx : ‖x‖=1) (hy : ‖y‖=1) (h : ⟪x,y⟫= -cos a) :
    (stdGaussian E).map (pair x y) = (stdGaussian P2).map (pair fstAxis (dir a)) := by
  apply Measure.ext_of_charFun
  ext v
  rw [law,law,charFun_stdGaussian,charFun_stdGaussian]
  have eq : ‖v.fst • x + v.snd • y‖ = ‖v.fst • fstAxis + v.snd • dir a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_add_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
      hx,hy,unit,unit0,h,pair_dot]
  rw [eq]

def box (x y : ℝ) (u : P2) := hit u.fst x * hit u.snd y
def jointProb (a x y : ℝ) :=
  ∫ z : P2, hit ⟪z,fstAxis⟫ x * hit ⟪z,dir a⟫ y ∂stdGaussian _

theorem joint_law {u v : E} {a : ℝ} (hu : ‖u‖=1) (hv : ‖v‖=1) (h : ⟪u,v⟫= -cos a)
    (x y : ℝ) :
    (∫ z, hit ⟪z,u⟫ x * hit ⟪z,v⟫ y ∂stdGaussian E) = jointProb a x y := by
  have aux {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (i j : F) :
      (∫ z, box x y z ∂(stdGaussian F).map (pair i j)) =
      ∫ z, hit ⟪z,i⟫ x * hit ⟪z,j⟫ y ∂stdGaussian F := by
    rw [integral_map (continuous_pair _ _).measurable.aemeasurable
      ((show Measurable (box x y) by unfold box;fun_prop).aestronglyMeasurable)]
    rfl
  rw [←aux,twins hu hv h,aux,jointProb]

end BOne.Gauss

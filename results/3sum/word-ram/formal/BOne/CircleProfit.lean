import BOne.CircleVary
import BOne.AxisAffine

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Radial Word3
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  {a b c m r s t : ℝ} {σ ρ d : ℝ}
variable {M : Model K X} {A : Prices.Atlas K X}

namespace Fan
variable (f : Fan T)

def base (s t : ℝ) : Finset X := {T.vertex,T.scale s f.y,T.scale t f.z}
def benefit (A : Prices.Atlas K X) (r d x y : ℝ) :=
  Axis.inc A (f.base (d/x) (d/y)) (T.scale r f.x)

theorem benefit_eq (h : CATZero X) (A : Prices.Atlas K X) (hp : Geom.AdmitsPrices K)
    (r : ℝ) {x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    f.charge A r (d/x) (d/y) = f.benefit A r d x y +
      ((d/x+d/y+chord f.axial (d/x) (d/y))/2) := by
  have he := f.without A h hp (div_pos hd hx).le (div_pos hd hy).le
  rw [benefit,Axis.inc,base,charge,Finset.insert_comm (T.scale r f.x) T.vertex]
  linarith only [he]

theorem benefit_monotone (A : Prices.Atlas K X) (g : Gains T A)
    (r : ℝ) (hd : 0 < d) {x y x' y' v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hv : v ∈ Icc (0:ℝ) 1) :
    min (f.benefit A r d x y) (f.benefit A r d x' y') ≤
      f.benefit A r d (Gain.mix x x' v) (Gain.mix y y' v) := by
  let Y : Bool → X := fun b => if b then T.scale d f.y else T.scale d f.z
  let w := fun (x y : ℝ) (b : Bool) => if b then x else y
  have he (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      Axis.joined T {T.vertex} Y (w x y) = f.base (d/x) (d/y) := by
    ext u
    simp only [Axis.joined,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,
      true_and,Bool.exists_bool,feeSites,Y,w,Bool.false_eq_true,↓reduceIte,
      T.scale_mul (inv_nonneg.mpr hy.le) hd.le,T.scale_mul (inv_nonneg.mpr hx.le) hd.le,
      base,Finset.mem_insert,div_eq_inv_mul]
    grind
  have hp (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : Press.Pos (w x y) := by
    rintro (_|_) <;> assumption
  have h1 := Axis.affine T A g {T.vertex} (by simp) Y (T.scale r f.x)
    (hp x y hx hy) (hp x' y' hx' hy') hv
  have e : Filtration.blend (w x y) (w x' y') v =
      w (Gain.mix x x' v) (Gain.mix y y' v) := by
    funext i
    cases i <;> rfl
  rw [e,he x y hx hy,he x' y' hx' hy',
    he _ _ (Gain.mix_pos hx hx' hv) (Gain.mix_pos hy hy' hv)] at h1
  exact h1

end Fan

theorem scale_overlap {x y : ℝ} (ha : -1 ≤ a) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    chord a (d/x) (d/y) = d/x+d/y-2*d*overlap a x y := by
  rw [div_eq_mul_inv,div_eq_mul_inv,scale a _ _ hd.le]
  linarith only [congrArg (fun z => d*z) (overlap_eq ha hx hy)]

def constant (a σ ρ r : ℝ) := r*(sin a - (1-σ+ρ))

theorem identity (h : CATZero X) (A : Prices.Atlas K X) (hp : Geom.AdmitsPrices K)
    (f : Fan T) (ha : cos a ≤ f.axial) (σ ρ r : ℝ) {x y : ℝ}
    (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    r*sin a + chord (cos a) (d/x) (d/y) - (1-σ)*(r+d/x+d/y) -
      σ*f.charge A r (d/x) (d/y) - ρ*(r+d/x+d/y) =
    constant a σ ρ r - d*obstacle (cos a) f.axial σ ρ x y -
      σ*f.benefit A r d x y := by
  rw [f.benefit_eq h A hp _ hd hx hy,scale_overlap (neg_one_le_cos a) hd hx hy,
    scale_overlap ((neg_one_le_cos a).trans ha) hd hx hy,constant,obstacle]
  ring

end BOne.Circle

import BOne.PlanarMetric
import BOne.LineCompare
import BOne.WidthDrop

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 860000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Planar
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Line Filter WithLp

open Finset
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}

def trace (x y z : Space) := ({0,x,y,z} : Finset Space)

def Shadow (K : Type) [Field K] : Prop :=
  ∀ {Y : Type} [MetricSpace Y] [CompleteSpace Y] (M : Model K Y) (E : Basis M.T)
    (x y z : Y) (u v w : Plane) (a b c : ℝ),
    E.coord x=0 → E.coord y=0 → E.coord z=0 →
    ‖u‖^2=M.T.normSq x → ‖v‖^2=M.T.normSq y → ‖w‖^2=M.T.normSq z →
    0 < a → 0 < b → 0 < c →
    Median.stationary M.T a b c x y z → a • u+b • v+c • w=0 →
    ∀ i j k e : ℝ, |e|=1 →
      J M.A M.T {M.T.vertex,E.atPoint M.cat i x,E.atPoint M.cat j y,E.atPoint M.cat k z}
        (E.vector e) ≤
        Width.shade (trace (join i u) (join j v) (join k w)) (join e 0)

theorem off (E : Basis T) (x : X) (h : CATZero X) {r : ℝ} (hr : 0 < r) :
    E.coord (T.scale r (E.rest h x)) = 0 := by
  rw [Basis.coord,T.pairing_scale_right hr.le]
  change r*E.coord _ = _
  rw [E.rest_orthogonal,mul_zero]

theorem scale_norm (T : ConeData X) {u : Plane} {x : X} {r : ℝ} (hr : 0 < r)
    (h : ‖u‖^2=T.normSq x) : ‖r • u‖^2=T.normSq (T.scale r x) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,h,T.normSq_scale hr.le]

theorem scale_balance {a b c r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    {x y z : X} (h : Median.stationary T a b c x y z) :
    Median.stationary T (a/r) (b/s) (c/t) (T.scale r x) (T.scale s y) (T.scale t z) := by
  intro q
  rw [T.pairing_scale_left hr.le,T.pairing_scale_left hs.le,T.pairing_scale_left ht.le,
    ←mul_assoc,←mul_assoc (b/s),←mul_assoc (c/t),div_mul_cancel₀ _ hr.ne',
    div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ ht.ne']
  exact h q

theorem scale_sum {a b c r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    {u v w : Plane} (h : a • u+b • v+c • w=0) :
    (a/r) • (r • u)+(b/s) • (s • v)+(c/t) • (t • w)=0 := by
  rwa [smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ hr.ne',
    div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ ht.ne']

theorem project (E : Basis T) (h : CATZero X) (x : X)
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    E.atPoint h s (T.scale r x) =
      E.atPoint h (s+r*E.coord x) (T.scale r (E.rest h x)) := by
  rw [←E.combine h,←E.at_scale h _ hr.le,E.recover]

theorem place (a b r e : ℝ) (u : Plane) :
    r • join a u + -(b • join e 0) = join (e*(-b)+r*a) (r • u) := by
  apply ofLp_injective 2
  apply Prod.ext <;> simp [join]
  ring

end BOne.Planar

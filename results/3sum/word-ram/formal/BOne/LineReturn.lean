import BOne.LineBasis
import BOne.AxisShift
import BOne.CircleTrial

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

/-! Horizontal axis and transverse balance at the displaced
quadratic center of three unit vectors. -/
open TangentCone Circle
variable {X : Type} [MetricSpace X] {T : ConeData X} (h : CATZero X)
  {p : X} (hd : 0 < dist T.vertex p)

def axial : Basis (coneData h p) where
  up := (coneData h p).scale (dist T.vertex p)⁻¹ (Axis.axis T h p)
  dn := (coneData h p).scale (dist T.vertex p)⁻¹ (back T h p)
  unit := by
    rw [ConeData.normSq_scale _ (by positivity),axis_norm,ConeData.normSq,←mul_pow,
      inv_mul_cancel₀ hd.ne',one_pow]
  split z := opposite_mul (Axis.split T h p) (inv_nonneg.mpr hd.le) z

theorem read (x : X) :
    (axial h hd).coord (send T h p x) = (dist T.vertex p)⁻¹ * T.pairing p x :=
  ((coneData h p).pairing_scale_left (inv_nonneg.mpr hd.le) _ _).trans
    (congrArg ((dist T.vertex p)⁻¹ * ·) (send_dot T h p x))

theorem direction :
    (coneData h p).scale (dist T.vertex p) (axial h hd).up = Axis.axis T h p := by
  change (coneData h p).scale (dist T.vertex p) ((coneData h p).scale _ _) = _
  rw [ConeData.scale_mul _ hd.le (inv_nonneg.mpr hd.le),mul_inv_cancel₀ hd.ne',ConeData.scale_one]

theorem undo (x : X) (w : TangentCone h p) :
    (coneData h p).pairing (log h p x) w =
    (coneData h p).pairing (send T h p x) w -
      dist T.vertex p * (axial h hd).coord w := by
  have q := (axis_central T h p).dot (Geom.tangentCAT h p) (log h p x) w
  change (coneData h p).pairing (send T h p x) w = _ at q
  conv_rhs => rw [q]
  rw [←direction h hd,ConeData.pairing_scale_left _ hd.le]
  unfold Basis.coord
  ring

theorem axial_sum {a b c : ℝ} (x y z : X)
    (balance : Median.stationary (coneData h p) a b c
      (log h p x) (log h p y) (log h p z)) :
    a*(axial h hd).coord (send T h p x) +
    b*(axial h hd).coord (send T h p y) +
    c*(axial h hd).coord (send T h p z) = (a+b+c)*dist T.vertex p := by
  let E := axial h hd
  have hh := balance E.up
  have gg := balance E.dn
  have e (u) : (coneData h p).pairing (log h p u) E.up =
      E.coord (send T h p u)-dist T.vertex p := by
    rw [undo h hd,ConeData.pairing_comm _ (send T h p u),show (axial h hd).coord E.up=1 by
      exact ((coneData h p).pairing_self E.up).trans E.unit,mul_one]
    rfl
  have e' (u) : (coneData h p).pairing (log h p u) E.dn =
      -(E.coord (send T h p u)-dist T.vertex p) := by
    have q := E.split (log h p u)
    rw [ConeData.pairing_comm _ E.up,ConeData.pairing_comm _ E.dn,e u] at q
    linarith only [q]
  rw [e,e,e] at hh
  rw [e',e',e'] at gg
  change a*E.coord _ + b*E.coord _ +c*E.coord _ = _
  linarith only [hh,gg]

theorem residual {a b c : ℝ} (x y z : X)
    (balance : Median.stationary (coneData h p) a b c
      (log h p x) (log h p y) (log h p z)) :
    let rest := fun w => (axial h hd).rest (Geom.tangentCAT h p) (send T h p w)
    Median.stationary (coneData h p) a b c (rest x) (rest y) (rest z) := by
  intro u w
  have ht := balance w
  rw [undo h hd,undo h hd,undo h hd] at ht
  have he := axial_sum h hd x y z balance
  dsimp only [u]
  rw [Basis.rest_dot,Basis.rest_dot,Basis.rest_dot]
  linarith only [ht,congrArg (fun t => t*(axial h hd).coord w) he]

end BOne.Line

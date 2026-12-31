import Word3.GeomBase
import Word3.Atlas

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Metric dilations and extremal prices over an arbitrary field. -/
variable {X K S : Type} [MetricSpace X] [Field K] (T : ConeData X)

theorem distance {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    dist (T.scale r x) (T.scale r y) = r*dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [T.radial_metric r r hr hr,mul_pow]
  ring

theorem length {r : ℝ} (hr : 0 ≤ r) (x : X) :
    dist T.vertex (T.scale r x) = r*dist T.vertex x := by
  simpa only [T.scale_vertex hr] using distance T hr T.vertex x

theorem apart {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : X) :
    dist (T.scale r x) (T.scale s x) = |r-s| * dist T.vertex x := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [T.radial_metric r s hr hs,dist_self,mul_pow,sq_abs]
  ring

theorem small {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (x : X) :
    dist (T.scale r x) x = (1-r)*dist T.vertex x := by
  simpa only [T.scale_one,abs_of_nonpos (sub_nonpos.mpr hr'),neg_sub] using
    apart T hr zero_le_one x

theorem factor {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) (x : X) :
    dist T.vertex (T.scale r x) = r/s * dist T.vertex (T.scale s x) ∧
    dist (T.scale r x) (T.scale s x) = (1-r/s)*dist T.vertex (T.scale s x) := by
  rw [length T hr.le,length T hs.le,apart T hr.le hs.le,abs_of_nonpos (sub_nonpos.mpr hrs)]
  constructor <;> field_simp
  ring

variable [Fintype S] [DecidableEq S] [Nonempty S]
variable (A : Prices.Atlas K X)

theorem decreasing (v : S → X) (U : Tensor K S) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r ≤ s) :
    r⁻¹*A.price (T.scale r ∘ v) U ≤ s⁻¹*A.price (T.scale s ∘ v) U := by
  have hh := A.chord (x:=fun _ => T.vertex) (y:=T.scale s ∘ v) (z:=T.scale r ∘ v)
    (div_nonneg hr.le hs.le) ((div_le_one hs).mpr hrs)
    (fun i => (factor T hr hs hrs (v i)).1) (fun i => (factor T hr hs hrs (v i)).2) U
  rw [A.collapsed (fun _ : S => T.vertex) (fun _ _ => dist_self _),mul_zero,zero_add] at hh
  rw [inv_mul_le_iff₀ hr]
  exact hh.trans_eq (by ring)

def Homogeneous : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (v : I → X) (U : Tensor K I) (r : ℝ), 0 < r →
    A.price (T.scale r ∘ v) U = r*A.price v U

end BOne.Radial

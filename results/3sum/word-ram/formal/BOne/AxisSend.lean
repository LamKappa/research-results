import BOne.AxisPole

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Filter Finset Radial

/-! The return is the logarithm at a cone point followed by translation
along the new axis. It fixes the origin and preserves every radius. -/
open TangentCone
variable {X : Type} [MetricSpace X] (T : ConeData X) (h : CATZero X) (p : X)

theorem line : Pole p (T.scale 2 p) T.vertex := by
  have hx : dist p (T.scale 2 p) = dist T.vertex p := by
    simpa only [T.scale_one,show |(1:ℝ)-2|=1 by norm_num,one_mul] using
      apart T zero_le_one (show (0:ℝ) ≤ 2 by norm_num) p
  refine ⟨hx.trans (dist_comm _ _),?_,?_⟩
  · rw [dist_comm, length T (by norm_num),hx]
  intro z
  have e := T.radial_metric 2 1 (by norm_num) zero_le_one p z
  rw [T.scale_one] at e
  rw [chord,chord,hx,dist_comm p T.vertex,e]
  ring

def axis := log h p (T.scale 2 p)
def back := log h p T.vertex
def send := (coneData h p).add (Geom.tangentCAT h p) (axis T h p) ∘ log h p

theorem split (z : TangentCone h p) :
    (coneData h p).pairing (axis T h p) z + (coneData h p).pairing (back T h p) z = 0 :=
  (line T p).all h z

theorem axis_central : Horizontal (coneData h p) (axis T h p) := (line T p).central h

theorem back_central : Horizontal (coneData h p) (back T h p) := (line T p).flip.central h

theorem axis_dot (z : X) :
    (coneData h p).pairing (axis T h p) (log h p z) = T.pairing p z - T.normSq p := by
  have eq := (line T p).flip.exact h z
  change (coneData h p).pairing (back T h p) (log h p z) = chord p T.vertex z at eq
  have he := split T h p (log h p z)
  rw [eq,chord,dist_comm p T.vertex] at he
  unfold ConeData.pairing ConeData.normSq at he ⊢
  linarith only [he]

theorem axis_norm : (coneData h p).normSq (axis T h p) = T.normSq p := by
  rw [axis,((line T p).opposite h).1,normSq_log,dist_comm]
  rfl

theorem base : send T h p T.vertex = (coneData h p).vertex :=
  (coneData h p).add_opposite (Geom.tangentCAT h p) ((line T p).opposite h)

theorem send_dot (z : X) :
    (coneData h p).pairing (axis T h p) (send T h p z) = T.pairing p z := by
  rw [send,Function.comp_apply,ConeData.pairing_add_left,axis_dot,axis_norm]
  ring

theorem send_norm (z : X) :
    (coneData h p).normSq (send T h p z) = T.normSq z := by
  rw [send,Function.comp_apply,ConeData.normSq_add,axis_norm,normSq_log,axis_dot,
    T.dist_sq]
  ring

theorem send_dist (x y : X) : dist (send T h p x) (send T h p y) ≤ dist x y := by
  rw [send,Function.comp_apply,Function.comp_apply,
    ((axis_central T h p).iso (Geom.tangentCAT h p)).dist_eq]
  exact dist_log_le h p x y

theorem send_pair (x y : X) :
    T.pairing x y ≤ (coneData h p).pairing (send T h p x) (send T h p y) := by
  unfold ConeData.pairing
  rw [send_norm,send_norm]
  linarith only [(sq_le_sq₀ dist_nonneg dist_nonneg).mpr (send_dist T h p x y)]

theorem send_scale (z : X) {r : ℝ} (hr : 0 ≤ r) :
    send T h p (T.scale r z) = (coneData h p).scale r (send T h p z) := by
  apply Axis.test (coneData h p)
  rw [send_norm,ConeData.normSq_scale _ hr,ConeData.normSq_scale _ hr,send_norm,
    ConeData.pairing_scale_right _ hr]
  have hh := send_pair T h p (T.scale r z) z
  rw [T.pairing_scale_left hr,T.pairing_self] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hr]

end BOne.Axis

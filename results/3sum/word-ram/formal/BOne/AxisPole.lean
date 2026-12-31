import BOne.AxisPrice
import Word3.GeomSlopes

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Filter Finset Radial

/-! A line with equality in the quadratic midpoint test splits the
entire completed tangent, not just the finitely many logged tips. -/
open TangentCone UniformSpace
variable {X : Type} [MetricSpace X] (h : CATZero X) (p : X)

def chord (p x z : X) := (dist p x^2+dist p z^2-dist x z^2)/2

theorem log_bound (x z : X) :
    chord p x z ≤ (coneData h p).pairing (log h p x) (log h p z) := by
  rw [ConeData.pairing,normSq_log,normSq_log]
  unfold chord
  linarith only [(sq_le_sq₀ dist_nonneg dist_nonneg).mpr (dist_log_le h p x z)]

theorem radial_log (u : TangentRay h p) :
    (u : TangentCone h p) = (coneData h p).scale u.weight (log h p u.point) := by
  change _ = scaleN h p _ (TangentRay.log h p u.point)
  rw [scaleN_coe,Real.toNNReal_coe]
  simp [TangentRay.scale,TangentRay.log]

theorem dots {Y : Type} [MetricSpace Y] (T : ConeData Y) (x : Y) :
    Continuous (T.pairing x) := by
  unfold ConeData.pairing ConeData.normSq
  fun_prop

theorem horizontal_logs (x y : TangentCone h p)
    (he : ∀ z, (coneData h p).pairing x (log h p z) +
      (coneData h p).pairing y (log h p z) = 0) :
    ∀ w, (coneData h p).pairing x w + (coneData h p).pairing y w = 0 := by
  intro w
  induction w using Completion.induction_on with
  | hp => exact isClosed_eq ((dots _ x).add (dots _ y)) continuous_const
  | ih u =>
    rw [radial_log h p u,ConeData.pairing_scale_right _ u.weight.coe_nonneg,
      ConeData.pairing_scale_right _ u.weight.coe_nonneg,←mul_add,he,mul_zero]

structure Pole (p x y : X) : Prop where
  equal : dist p x = dist p y
  span : dist x y = 2*dist p x
  line : ∀ z, chord p x z + chord p y z = 0

variable {p x y : X}

theorem Pole.opposite (w : Pole p x y) :
    (coneData h p).Opposite (log h p x) (log h p y) := by
  have he : p = h.segment x y (1/2) :=
    h.eq_segment_of_dist (by constructor <;> norm_num)
      (by rw [dist_comm x p,w.span];ring) (by rw [w.span,w.equal];ring)
  have hm : dist (log h p x) (log h p y) = dist x y := by
    rw [he]
    exact Geom.Chord.log_chord h x y (by constructor <;>norm_num)
  unfold ConeData.Opposite ConeData.pairing
  rw [normSq_log,normSq_log,hm,w.span,w.equal]
  exact ⟨rfl,by ring⟩

theorem Pole.exact (w : Pole p x y) (z : X) :
    (coneData h p).pairing (log h p x) (log h p z) = chord p x z := by
  have hs := (coneData h p).opposite_pairing (Geom.tangentCAT h p) (w.opposite h) (log h p z)
  linarith only [hs,log_bound h p x z,log_bound h p y z,w.line z]

theorem Pole.flip (w : Pole p x y) : Pole p y x :=
  ⟨w.equal.symm,(dist_comm _ _).trans (w.span.trans (by rw [w.equal])),
    fun z => (add_comm _ _).trans (w.line z)⟩

theorem Pole.all (w : Pole p x y) (u : TangentCone h p) :
    (coneData h p).pairing (log h p x) u + (coneData h p).pairing (log h p y) u = 0 :=
  horizontal_logs h p _ _ (fun z => by rw [w.exact h,w.flip.exact h,w.line]) u

theorem Pole.central (w : Pole p x y) : Horizontal (coneData h p) (log h p x) :=
  ⟨_,w.all h⟩

end BOne.Axis

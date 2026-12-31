import BOne.AxisLift

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

/-! Signed coordinates on an axis that splits off from the cone. -/
variable {X : Type} [MetricSpace X]
structure Basis (T : ConeData X) where
  up : X
  dn : X
  unit : T.normSq up=1
  split : ∀ z, T.pairing up z + T.pairing dn z=0

namespace Basis
variable {T : ConeData X} (E : Basis T)
def rev : Basis T :=
  ⟨E.dn,E.up,(opposites E.split).1.symm.trans E.unit,fun z => (add_comm _ _).trans (E.split z)⟩

def vector (r : ℝ) := if 0 ≤ r then T.scale r E.up else T.scale (-r) E.dn
def coord (x : X) := T.pairing E.up x

theorem signed (r : ℝ) (x : X) : T.pairing (E.vector r) x = r*E.coord x := by
  unfold vector coord
  split
  · exact T.pairing_scale_left ‹_› _ _
  rename_i h
  rw [T.pairing_scale_left (neg_nonneg.mpr (le_of_not_ge h))]
  linarith only [congrArg (fun t => r*t) (E.split x)]

theorem on_axis (r : ℝ) : E.coord (E.vector r) = r := by
  rw [coord,T.pairing_comm,E.signed,coord,T.pairing_self,E.unit,mul_one]
theorem pair (r s : ℝ) : T.pairing (E.vector r) (E.vector s) = r*s := by
  rw [E.signed,E.on_axis]
theorem sq (r : ℝ) : T.normSq (E.vector r) = r^2 := by
  rw [←T.pairing_self,E.pair,pow_two]

theorem len : dist T.vertex E.up=1 :=
  (sq_eq_sq₀ dist_nonneg zero_le_one).mp (E.unit.trans (one_pow _).symm)

theorem length (r : ℝ) : dist T.vertex (E.vector r)=|r| :=
  (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp ((E.sq _).trans (sq_abs _).symm)

theorem neg (r : ℝ) (z : X) :
    T.pairing (E.vector r) z + T.pairing (E.vector (-r)) z = 0 := by
  rw [E.signed,E.signed];ring
theorem horizontal (r : ℝ) : Horizontal T (E.vector r) := ⟨_,E.neg r⟩
theorem up_central : Horizontal T E.up := ⟨_,E.split⟩
theorem one : E.vector 1 = E.up := by
  rw [vector,ite_eq_left zero_le_one,T.scale_one]
theorem zero : E.vector 0=T.vertex := by rw [vector,ite_eq_left le_rfl,T.scale_zero]
theorem scale {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : T.scale t (E.vector r) = E.vector (t*r) := by
  apply Axis.ext T
  intro w
  rw [T.pairing_scale_left ht,E.signed,E.signed,mul_assoc]
theorem segment (s t : ℝ) : dist (E.vector s) (E.vector t) = |s-t| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [T.dist_sq,E.sq,E.sq,E.pair,sq_abs]
  ring

variable (h : CATZero X)
def atPoint (r : ℝ) (x : X) := T.add h (E.vector r) x
def rest (x : X) := E.atPoint h (-(E.coord x)) x

theorem pairing (r : ℝ) (x y : X) :
    T.pairing (E.atPoint h r x) y = r*E.coord y + T.pairing x y := by
  rw [atPoint,(E.horizontal r).dot h,E.signed]
theorem coord_at (r : ℝ) (x : X) : E.coord (E.atPoint h r x) = r + E.coord x := by
  rw [coord,T.pairing_comm,E.pairing,coord,T.pairing_self,E.unit,mul_one,T.pairing_comm]
  rfl
theorem rest_dot (x y : X) :
    T.pairing (E.rest h x) y = T.pairing x y - E.coord x * E.coord y := by
  rw [rest,E.pairing];ring
theorem rest_orthogonal (x : X) : E.coord (E.rest h x) = 0 := by
  rw [rest,E.coord_at,neg_add_cancel]
theorem rest_sq (x : X) : T.normSq (E.rest h x) = T.normSq x - (E.coord x)^2 := by
  rw [rest,atPoint,T.normSq_add,E.sq,E.signed]
  ring
theorem recover (x : X) : E.atPoint h (E.coord x) (E.rest h x) = x := by
  apply Axis.ext T
  intro w
  rw [E.pairing,E.rest_dot]
  ring
end Basis

end BOne.Line

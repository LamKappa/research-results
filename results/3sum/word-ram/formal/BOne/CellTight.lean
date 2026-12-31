import BOne.CellPair

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! A horizontal mark reduces the trial to a matched pair. -/
open Planar
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable {H : Frame T E} {x y z : X} {u v w : Plane} {a b c : ℝ}

theorem tight (h : CATZero X) (hb : 0 < b) (hc : 0 < c)
    (stat : Median.stationary T a b c T.vertex y z)
    (hv : ‖v‖^2=T.normSq y) (hw : ‖w‖^2=T.normSq z)
    (eq : b • v+c • w=0) : Match T y z v w := by
  have h1 := stat y
  have h2 := stat z
  rw [T.pairing_vertex,T.pairing_self,T.pairing_comm z y] at h1
  rw [T.pairing_vertex,T.pairing_self] at h2
  have he : 2*b*c*⟪v,w⟫ = -b^2*T.normSq y-c^2*T.normSq z := by
    have q := inner_scaled (u:=0) (a:=0) (b:=b) (c:=c) (v:=v) (w:=w)
      (by simpa using eq)
    rw [hv,hw] at q
    linarith only [q]
  have hz : 0 ≤ b^2*T.normSq y+c^2*T.normSq z+2*b*c*T.pairing y z := by
    have q := T.normSq_nonneg (T.add h (T.scale b y) (T.scale c z))
    rw [T.normSq_add,T.normSq_scale hb.le,T.normSq_scale hc.le,
      T.pairing_scale hb.le hc.le] at q
    linarith only [q]
  refine ⟨hv.symm,hw.symm,?_⟩
  apply mul_left_cancel₀ (by positivity : 2*b*c≠0)
  linarith only [he,hz,mul_nonpos_of_nonneg_of_nonpos hb.le h1,
    mul_nonpos_of_nonneg_of_nonpos hc.le h2]

theorem null (h : CATZero X) (stat : Median.stationary T a b c x y z)
    (hb : 0 < b) (hc : 0 < c) (h0 : T.normSq x=0)
    (hu : ‖u‖^2=T.normSq x) (hv : ‖v‖^2=T.normSq y) (hw : ‖w‖^2=T.normSq z)
    (e : a • u+b • v+c • w=0) :
    x=T.vertex ∧ u=0 ∧ Match T y z v w := by
  have he := (T.normSq_eq_zero x).mp h0
  have h1 : u=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hu.trans h0))
  rw [he] at stat
  rw [h1,smul_zero,zero_add] at e
  exact ⟨he,h1,tight h hb hc stat hv hw e⟩

end BOne.Cell

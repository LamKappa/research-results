import BOne.CellProject

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Free variation of all trial angles. This is a direct counterpart
of (6.1). Using the alternating sum removes any need for an
extra positivity condition on the perturbed thresholds. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c α β γ l m n d f g ε C τ : ℝ}
  {u v w : Plane}
variable {G : Frame M.T (Aug E)} {N : Finset E} {e i j k : E}
open TangentCone

theorem Paid.free [Infinite K] [CompleteSpace X] (P : Paid N e i j k C)
    (fl : Flat K) (prices : Geom.AdmitsPrices K) (he : ‖e‖=1) (hpk : 0 ≤ peak K ε)
    (q : Close r s t d f g a b c ε C τ) (Y : Rig M H x y z r s t) :
    net M H N e x y z i j k a b c ε ≤ peak K ε * mass N e := by
  by_cases h : Median.stationary M.T a b c x y z
  · exact Cell.upper fl q.he.le N e he i j k
      (show Rig M H x y z a b c from ⟨Y.hx,Y.hy,Y.hz,Y.ex,Y.ey,Y.ez,
        q.tri.hi,q.tri.hj,q.tri.hk,q.sum,h⟩)
  obtain ⟨p,hp,hs⟩ := Line.displaced M.cat q.tri.hi q.tri.hj q.tri.hk h
  obtain ⟨A,lt⟩ := Axis.choose M.cat p M.A
  let R := Line.returned M.cat p prices lt
  let G := H.lift M.cat p
  let B := Line.axial M.cat hp
  let F := send M.T M.cat p
  have hb : G.Vert B.up := H.perp M.cat hp Y.hx Y.hy Y.hz
    (by rw [q.sum];exact one_pos) hs
  have hn : drift r s t (B.coord (F x)) (B.coord (F y)) (B.coord (F z)) ≤ 0 := by
    unfold drift F B
    rw [Line.read,Line.read,Line.read,M.T.pairing_comm p x,M.T.pairing_comm p y,
      M.T.pairing_comm p z]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (Y.stat p)]
  have hu : 0 ≤ drift a b c (B.coord (F x)) (B.coord (F y)) (B.coord (F z)) := by
    unfold drift F B
    rw [Line.axial_sum M.cat hp x y z hs,q.sum,one_mul]
    exact hp.le
  have hv := P.transverse (M:=R) (H:=G) fl he hpk q B hb (H.lift_zero M.cat Y.hx)
    (H.lift_zero M.cat Y.hy) (H.lift_zero M.cat Y.hz)
    ((send_norm ..).trans Y.ex) ((send_norm ..).trans Y.ey) ((send_norm ..).trans Y.ez)
    hn hu (Line.residual M.cat hp x y z hs)
  refine le_trans ?_ hv
  refine sub_le_sub ?_ le_rfl
  refine sub_le_sub ?_ le_rfl
  exact H.lift_slope M.cat lt M.disc R.disc M.hom N e i j k x y z

end BOne.Cell

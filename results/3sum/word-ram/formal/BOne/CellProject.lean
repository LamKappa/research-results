import BOne.CellCredit
import BOne.CellAppend

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Work in an arbitrary product that already has the extra
axis. First normalize the return and apply the global bound, then
use the angle estimate in the old cell. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c α β γ l m n d f g ε C τ : ℝ}
  {u v w : Plane}
variable {G : Frame M.T (Aug E)} {N : Finset E} {e i j k : E}

theorem Paid.transverse [CompleteSpace X] (P : Paid N e i j k C)
    (fl : Flat K) (he : ‖e‖=1) (hpk : 0 ≤ peak K ε) (q : Close r s t d f g a b c ε C τ)
    (B : Line.Basis M.T) (hb : H.Vert B.up)
    (hx : H.Vert x) (hy : H.Vert y) (hz : H.Vert z)
    (ex : M.T.normSq x=1) (ey : M.T.normSq y=1) (ez : M.T.normSq z=1)
    (hn : drift r s t (B.coord x) (B.coord y) (B.coord z) ≤ 0)
    (hp : 0 ≤ drift a b c (B.coord x) (B.coord y) (B.coord z))
    (h : Median.stationary M.T a b c (B.rest M.cat x) (B.rest M.cat y) (B.rest M.cat z)) :
    net M H N e x y z i j k a b c ε ≤ peak K ε * mass N e := by
  obtain ⟨u,v,w,hu,hv,hw,eq⟩ := Planar.balance q.tri.hi q.tri.hj q.tri.hk h
  have Y : Data (H.append M.cat B hb) (B.rest M.cat x) (B.rest M.cat y) (B.rest M.cat z)
      u v w a b c :=
    ⟨H.extend_vert M.cat B hb hx,H.extend_vert M.cat B hb hy,H.extend_vert M.cat B hb hz,
      hu,hv,hw,q.tri.hi,q.tri.hj,q.tri.hk,h,eq⟩
  rw [B.rest_sq,ex] at hu
  rw [B.rest_sq,ey] at hv
  rw [B.rest_sq,ez] at hw
  obtain ⟨α,β,γ,D⟩ := spin_exists hu hv hw eq
  have h1 := P.credit D Y fl he q.he.le q.sum hpk
  rw [H.extend_real] at h1
  have h2 := D.total q hn hp N e i j k
  unfold net deficit
  linarith only [h1,h2]

end BOne.Cell

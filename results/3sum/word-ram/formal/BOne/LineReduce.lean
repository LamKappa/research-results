import BOne.LineLimit
import BOne.CircleSharp

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

open TangentCone Circle
variable {X K : Type} [Field K] [Infinite K] [MetricSpace X] [CompleteSpace X]

theorem Lifted.boundary (H : Lifted K) (prices : Geom.AdmitsPrices K) : Boundary K := by
  intro Y _ _ M f a b c ha hb hc stat hn r s t hr hs ht
  by_contra! bad
  apply hn
  apply implies_robust ha hb hc bad
  intro i j k hi hj hk hw
  obtain ⟨p,hp,hz⟩ := displaced M.cat hi hj hk hw
  obtain ⟨B,limit⟩ := Axis.choose M.cat p M.A
  let N := returned M.cat p prices limit
  let G := newFan M.cat p f
  let E := axial M.cat hp
  let v : Data := (E.coord G.x,E.coord G.y,E.coord G.z)
  have vv : v ∈ cube := by
    obtain ⟨x0,x1⟩ := coord_bound G E
    obtain ⟨y0,y1⟩ := coord_bound G.cycle E
    obtain ⟨z0,z1⟩ := coord_bound G.cycle.cycle E
    exact ⟨⟨x0,y0,z0⟩,x1,y1,z1⟩
  have hq : proofCost r s t ((i,j,k),v) ≤ f.charge M.A r s t := by
    exact (H N E G _ _ _ hi hj hk (residual M.cat hp f.x f.y f.z hz) r s t hr hs ht).trans
      (Line.contract M.cat p limit f hr hs ht)
  have hv : sum (i,j,k) v = (i+j+k)*dist M.T.vertex p := axial_sum M.cat hp _ _ _ hz
  refine ⟨v,vv,?_,(show 0 < (i+j+k)*dist M.T.vertex p by positivity).trans_eq hv.symm,hq⟩
  change a * (axial M.cat hp).coord (send M.T M.cat p f.x) +
    b * (axial M.cat hp).coord (send M.T M.cat p f.y) +
    c * (axial M.cat hp).coord (send M.T M.cat p f.z) ≤ 0
  rw [read,read,read,M.T.pairing_comm p f.x,M.T.pairing_comm p f.y,M.T.pairing_comm p f.z]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (stat p)]

theorem Lifted.sharp (H : Lifted K) (prices : Geom.AdmitsPrices K) : Sharp K :=
  Boundary.sharp (Lifted.boundary H prices) prices

end BOne.Line

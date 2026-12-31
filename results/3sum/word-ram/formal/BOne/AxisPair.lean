import BOne.AxisContract
import Word3.GeomAtlas

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! A rooted pair costs its Euclidean semiperimeter even when the
ambient space is branched. The return is taken at half of one tip. -/
open TangentCone Geom
variable {K X : Type} [Field K] [MetricSpace X] (h : CATZero X)
  {p x y : X}

theorem Pole.distance_log (w : Pole p x y) (z : X) :
    dist (log h p x) (log h p z) = dist x z := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [(coneData h p).dist_sq,normSq_log,normSq_log,w.exact h,chord]
  ring

theorem Pole.plane (B : Prices.Atlas K (TangentCone h p)) (prices : Geom.AdmitsPrices K) (w : Pole p x y) (z : X) :
    2 * Diagonal.cost B {log h p y,log h p x,log h p z} =
      dist y x + dist x z + dist z y := by
  obtain ⟨P,he⟩ := prices B
  have hu := Geom.ConePlane.plane_price (coneData h p) (tangentCAT h p) P
    (w.opposite h) (show (coneData h p).Parallel (log h p x) (log h p y) (log h p z)
      from w.all h _) one_pos one_pos
  rw [he, ConeData.scale_one,ConeData.scale_one,w.flip.distance_log h,w.distance_log h,
    dist_comm (log h p z),w.flip.distance_log h,dist_comm y z] at hu
  exact hu.symm

include h in
theorem pair (prices : Geom.AdmitsPrices K) (T : ConeData X) (A : Prices.Atlas K X) (x y : X) :
    2*Diagonal.cost A {T.vertex,x,y} =
      dist T.vertex x + dist x y + dist y T.vertex := by
  let p := T.scale (1/2) x
  obtain ⟨B,hB⟩ := Axis.choose h p A
  have hl : Pole p x T.vertex := by
    have w := line T p
    rw [show T.scale 2 p=x by
      unfold p
      rw [T.scale_mul (by norm_num) (by norm_num),show (2:ℝ)*(1/2)=1 by norm_num,T.scale_one]] at w
    exact w
  have hx := Pole.plane h B prices hl y
  have hc := hB.lift_price ![T.vertex,x,y] 2
  rw [←cost_triple,←cost_triple A] at hc
  change Diagonal.cost B {log h p T.vertex,log h p x,log h p y} ≤
    Diagonal.cost A {T.vertex,x,y} at hc
  obtain ⟨P,he⟩ := prices A
  have ht := P.triangle T.vertex x y
  rw [he] at ht
  exact le_antisymm ht (hx.symm.le.trans (mul_le_mul_of_nonneg_left hc (by norm_num)))

end BOne.Axis

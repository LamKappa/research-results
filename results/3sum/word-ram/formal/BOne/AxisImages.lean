import BOne.AxisLong

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

open TangentCone
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} {h : CATZero X}
    {p x y : X} {S : Finset X}

def cloud (T : ConeData X) (h : CATZero X) (p y : X) (s L : ℝ) (z : X) :=
  (coneData h p).scale L⁻¹ (log h p (slide T h (T.scale L z) y s))

theorem cloud_dist (hy : Horizontal T y) (h : CATZero X) (p z : X)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    dist (cloud T h p y s L z) (send T h p z) ≤
      L⁻¹ * (s*dist T.vertex y + dist T.vertex p) := by
  have e : send T h p z = (coneData h p).scale L⁻¹ (send T h p (T.scale L z)) := by
    rw [send_scale _ _ _ _ hL.le,ConeData.scale_mul _ (by positivity) hL.le,
      inv_mul_cancel₀ hL.ne',ConeData.scale_one]
  rw [e,cloud,distance _ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (dist_triangle _ (log h p (T.scale L z)) _).trans
  apply add_le_add
  · apply (dist_log_le ..).trans_eq
    rw [dist_comm,slide,(hy.mul hs.le).join h,length T hs.le]
  rw [send,Function.comp_apply,(axis_central T h p).join (Geom.tangentCAT h p)]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (axis_norm T h p).le

theorem cloud_lim (hy : Horizontal T y) (h : CATZero X) (p z : X) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun L => cloud T h p y s L z) atTop (𝓝 (send T h p z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const (s*dist T.vertex y+dist T.vertex p)
  rw [zero_mul] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [eventually_gt_atTop 0] with L hL using cloud_dist hy h p z hs hL

theorem inc_image {Y : Type} [MetricSpace Y] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (C : Prices.Atlas K Y) (v : I → Y) (u : Y) :
    inc C (univ.image v) u = C.price (fun i : Option I => i.elim u v) 2 - C.price v 2 := by
  rw [inc,←Diagonal.diagonal C (fun i : Option I => i.elim u v),Diagonal.diagonal C v]
  have he : (univ.image fun i : Option I => i.elim u v) = insert u (univ.image v) := by
    ext y
    simp [Option.exists,eq_comm]
  rw [he]

theorem inc_limit {Y : Type} [MetricSpace Y] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (C : Prices.Atlas K Y) (v : ℝ → I → Y) (w : I → Y) (u : Y)
    (hl : ∀ i, Tendsto (fun r => v r i) atTop (𝓝 (w i))) :
    Tendsto (fun r => inc C (univ.image (v r)) u) atTop (𝓝 (inc C (univ.image w) u)) := by
  have hk : Tendsto (fun r i => (i : Option I).elim u (v r)) atTop (𝓝 (fun i => i.elim u w)) := by
    apply tendsto_pi_nhds.mpr
    rintro (_|i)
    · exact tendsto_const_nhds
    exact hl i
  simp only [inc_image]
  exact (((continuous_price C 2).continuousAt.tendsto.comp hk).sub
    ((continuous_price C 2).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hl)))

end BOne.Axis

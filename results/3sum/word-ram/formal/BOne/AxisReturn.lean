import BOne.AxisImages

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! A bounded horizontal displacement disappears under large dilation.
Taking the two limits separately avoids any uniform tangent estimate. -/
open TangentCone
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} {h : CATZero X}
    {p x y : X} {S : Finset X} {A : Prices.Atlas K X}
    {B : Prices.Atlas K (TangentCone h p)}

def stageList (T : ConeData X) (h : CATZero X) (p y : X) (s L : ℝ) (S : Finset X) :=
  ((insert p (translated T h y s L S)).image (log h p)).image ((coneData h p).scale L⁻¹)

theorem stage_eq (T : ConeData X) (h : CATZero X) (p y : X) (s L : ℝ) (hL : 0 < L)
    (S : Finset X) : stageList T h p y s L S =
      insert (coneData h p).vertex (S.image (cloud T h p y s L)) := by
  have he : log h p p = (coneData h p).vertex := by
    symm
    exact dist_eq_zero.mp ((dist_vertex_log h p p).trans (dist_self _))
  simp only [stageList,translated,image_insert,image_image,he,
    ConeData.scale_vertex _ (inv_nonneg.mpr hL.le)]
  rfl

omit [MetricSpace X] in
theorem as_list {Y : Type} (S : Finset X) (u : Y) (v : X → Y) :
    insert u (S.image v) = univ.image (fun i : Option S =>
      i.elim u (fun z => v (z:X))) := by
  ext a
  simp [Option.exists,eq_comm]

theorem at_infinity (h : CATZero X) (p : X) (B : Prices.Atlas K (TangentCone h p))
    (hy : Horizontal T y) (hs : T.vertex ∈ S) (u : TangentCone h p)
    {s : ℝ} (h0 : 0 < s) :
    Tendsto (fun L => inc B (stageList T h p y s L S) u) atTop
      (𝓝 (inc B (S.image (send T h p)) u)) := by
  let v := fun (L : ℝ) (i : Option S) => i.elim (coneData h p).vertex
    (fun z => cloud T h p y s L (z:X))
  let w := fun (i : Option S) => i.elim (coneData h p).vertex
    (fun z => send T h p (z:X))
  have hw : univ.image w = S.image (send T h p) := by
    rw [show univ.image w = _ from (as_list S (coneData h p).vertex (send T h p)).symm]
    apply insert_eq_of_mem
    rw [←base T h p]
    exact mem_image_of_mem _ hs
  have ht := inc_limit B v w u (by
    rintro (_|i)
    · exact tendsto_const_nhds
    exact cloud_lim hy h p i h0)
  rw [hw] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [stage_eq _ _ _ _ _ _ hL,as_list]

variable (limit : Tangent h p A B) (disc : Disciplined A) (hom : Homogeneous T A)
include limit disc hom
theorem Tangent.initial (e : ∀ z, T.pairing x z+T.pairing y z = 0)
    (hs : T.vertex ∈ S) {s t L : ℝ} (h0 : 0 < s) (ht : 0 < t) (hL : 0 < L) :
    J A T S x - 2*dist T.vertex p/s ≤
      inc B (stageList T h p y s L S) ((coneData h p).scale t (send T h p x))/t := by
  have hb := limit.bound disc (translated T h y s L S) e h0 (mul_pos hL ht)
  have hc := mul_le_mul_of_nonneg_left (lower_diff h A disc hom p e hs h0 hL)
    (mul_pos hL ht).le
  have hh := hc.trans hb
  have hm := inc_scale B (coneData h p) limit.hom
    ((insert p (translated T h y s L S)).image (log h p))
    ((coneData h p).scale (L*t) (send T h p x)) (inv_pos.mpr hL)
  rw [ConeData.scale_mul _ (by positivity) (by positivity),inv_mul_cancel_left₀ hL.ne'] at hm
  unfold stageList
  rw [hm]
  field_simp
  linarith only [hh]

end BOne.Axis

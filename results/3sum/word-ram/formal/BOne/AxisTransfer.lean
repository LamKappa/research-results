import BOne.AxisReturn

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! The slope inequality on return, in the reverse direction from
the price inequality. -/
open TangentCone
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} {h : CATZero X}
    {p x : X} {S : Finset X} {A : Prices.Atlas K X}
    {B : Prices.Atlas K (TangentCone h p)}

theorem Tangent.slope (limit : Tangent h p A B) (disc : Disciplined A)
    (disc' : Disciplined B) (hom : Homogeneous T A) (hs : T.vertex ∈ S)
    (hx : Horizontal T x) :
    J A T S x ≤ J B (coneData h p) (S.image (send T h p)) (send T h p x) := by
  obtain ⟨y,he⟩ := hx
  have hy : Horizontal T y := ⟨x,fun z => (add_comm _ _).trans (he z)⟩
  have h1 : (coneData h p).vertex ∈ S.image (send T h p) := by
    rw [←base T h p];exact mem_image_of_mem _ hs
  have hh := derivative B (coneData h p) limit.hom disc' h1 (send T h p x)
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have h2 : Tendsto (fun s : ℝ => J A T S x - 2*dist T.vertex p/s) atTop (𝓝 (J A T S x)) := by
    have hl : Tendsto (fun s : ℝ => 2*dist T.vertex p/s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [sub_zero] using hl.const_sub (J A T S x)
  apply le_of_tendsto h2
  filter_upwards [eventually_gt_atTop 0] with s h0
  apply ge_of_tendsto ((at_infinity h p B hy hs
    ((coneData h p).scale t (send T h p x)) h0).div_const t)
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact limit.initial disc hom he hs h0 ht hL

theorem Tangent.reverse (limit : Tangent h p A B) (disc : Disciplined A)
    (disc' : Disciplined B) (hom : Homogeneous T A) (hs : T.vertex ∈ S)
    (he : Diagonal.cost B (S.image (send T h p)) = Diagonal.cost A S) (x : X) :
    J B (coneData h p) (S.image (send T h p)) (send T h p x) ≤ J A T S x := by
  have hh := derivative A T hom disc hs x
  have h1 : (coneData h p).vertex ∈ S.image (send T h p) := by
    rw [←base T h p];exact mem_image_of_mem _ hs
  refine le_of_tendsto_of_tendsto (derivative B _ limit.hom disc' h1 _) hh ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have ha := limit.contract T (insert (T.scale t x) S)
  rw [image_insert,send_scale T h p x ht.le] at ha
  unfold inc
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_sub ha le_rfl) ht.le

end BOne.Axis

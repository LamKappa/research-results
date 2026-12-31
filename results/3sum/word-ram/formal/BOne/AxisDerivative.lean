import BOne.AxisSlope

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Derivative interpretation and independent positive changes of
scale for any finite family of old marks. -/
variable {X K : Type} [MetricSpace X] [Field K] (A : Prices.Atlas K X)
    (T : ConeData X) {S U : Finset X} {r : ℝ}

theorem cost_scale (hom : Homogeneous T A) (S : Finset X) (hr : 0 < r) :
    Diagonal.cost A (S.image (T.scale r)) = r*Diagonal.cost A S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [Diagonal.cost]
  let _ : Nonempty S := hs.to_subtype
  rw [cost_image]
  change A.price (T.scale r ∘ (Subtype.val : S → X)) 2 = _
  rw [hom _ _ r hr]
  simp [Diagonal.cost,hs]

theorem inc_scale (hom : Homogeneous T A) (S : Finset X) (x : X) (hr : 0 < r) :
    inc A (S.image (T.scale r)) (T.scale r x) = r*inc A S x := by
  rw [inc,←image_insert,cost_scale A T hom _ hr,cost_scale A T hom _ hr,inc,mul_sub]

theorem ratio (hom : Homogeneous T A) (S : Finset X) (x : X) (hr : 0 < r) :
    inc A S (T.scale r x) / r = inc A (S.image (T.scale r⁻¹)) x := by
  have he := inc_scale A T hom S (T.scale r x) (inv_pos.mpr hr)
  rw [T.scale_mul (by positivity) hr.le,inv_mul_cancel₀ hr.ne',T.scale_one] at he
  rw [he,div_eq_inv_mul]

theorem derivative (hom : Homogeneous T A) (disc : Disciplined A) (hs : T.vertex ∈ S) (x : X) :
    Tendsto (fun r : ℝ => inc A S (T.scale r x)/r) (𝓝[>] 0) (𝓝 (J A T S x)) := by
  have hl := (jlim A T disc hs x).comp tendsto_inv_nhdsGT_zero
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (ratio A T hom S x ht).symm

theorem j_mono (disc : Disciplined A) (hs : T.vertex ∈ S) (he : S ⊆ U) (x : X) :
    J A T U x ≤ J A T S x := by
  refine le_of_tendsto_of_tendsto (jlim A T disc (he hs) x) (jlim A T disc hs x) ?_
  exact Eventually.of_forall fun _ => dec A disc
    ((show S.Nonempty from ⟨_,hs⟩).image _) (image_mono _ he) x

def Aligned (S U : Finset X) := ∀ z ∈ S, ∃ a : ℝ, 0 < a ∧ T.scale a z ∈ U

theorem j_aligned (disc : Disciplined A) (hs : T.vertex ∈ S)
    (hu : T.vertex ∈ U) (he : Aligned T S U) (x : X) :
    J A T U x ≤ J A T S x := by
  unfold J
  refine le_csInf ⟨_,⟨1,(one_pos : (0:ℝ)<1),rfl⟩⟩ ?_
  rintro _ ⟨s,hp,rfl⟩
  have hp : 0 < s := hp
  have hall : ∀ᶠ t in atTop, ∀ z ∈ S,
      Reach (U.image (T.scale t)) (T.scale s z) := by
    refine eventually_all_finset S |>.mpr (fun z hz => ?_)
    obtain ⟨a,ha,he⟩ := he z hz
    filter_upwards [eventually_ge_atTop (s/a),eventually_gt_atTop 0] with t ht ht'
    have hv := mem_image_of_mem (T.scale t) he
    rw [T.scale_mul ht'.le ha.le] at hv
    have h0 := mem_image_of_mem (T.scale t) hu
    rw [T.scale_vertex ht'.le] at h0
    exact Reach.scaled T h0 hv (mul_pos ht' ha) hp ((div_le_iff₀ ha).mp ht)
  obtain ⟨t,ht,ht'⟩ := (hall.and (eventually_gt_atTop 0)).exists
  apply (below A T U x ht').trans
  apply diminish A disc ((show S.Nonempty from ⟨_,hs⟩).image _)
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact ht u hu

theorem j_rescale (disc : Disciplined A) (hs : T.vertex ∈ S)
    (v : X → ℝ) (hv : ∀ z ∈ S, 0 < v z) (x : X) :
    J A T (S.image fun z => T.scale (v z) z) x = J A T S x := by
  have ht := mem_image_of_mem (fun z => T.scale (v z) z) hs
  rw [show T.scale (v T.vertex) T.vertex = T.vertex from T.scale_vertex (hv _ hs).le] at ht
  apply le_antisymm (j_aligned A T disc hs ht ?_ x) (j_aligned A T disc ht hs ?_ x)
  · exact fun z hz => ⟨v z,hv z hz,mem_image_of_mem _ hz⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have hp := hv z hz
  refine ⟨_,inv_pos.mpr hp,?_⟩
  rwa [T.scale_mul (by positivity) hp.le,inv_mul_cancel₀ hp.ne',T.scale_one]

end BOne.Axis

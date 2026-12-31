import BOne.AxisLimit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Exact homogeneity on arbitrary lists in the completion. -/
open TangentCone UniformSpace
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  [Nonempty I]

theorem continuous_price (A : Prices.Atlas K X) (U : Tensor K I) :
    Continuous (fun v : I → X => A.price v U) := by
  induction U using Quotient.inductionOn with
  | _ t =>
    change Continuous (fun v : I → X => A.price v (Tensor.ofRaw t))
    apply continuous_iff_continuousAt.mpr
    intro w
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    let cost (i : I) := Real.log (Fintype.card (t.leg i)) / Real.log 2
    have hv (i : I) : Tendsto (fun v : I → X => dist (v i) (w i)*cost i) (𝓝 w) (𝓝 0) := by
      simpa only [dist_self,zero_mul] using
        ((show Continuous (fun v : I → X => dist (v i) (w i)*cost i) by fun_prop).tendsto w)
    have h0 := tendsto_finsetSum univ (fun i _ => hv i)
    rw [sum_const_zero] at h0
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun v => (Real.dist_eq _ _).le.trans (A.move_cost t v w)) h0

variable {h : CATZero X} {p : X} {A : Prices.Atlas K X}
  {B : Prices.Atlas K (TangentCone h p)}
  (limit : Tangent h p A B)

include limit

theorem Tangent.dilate (v : I → TangentRay h p) (U : Tensor K I)
    {r : ℝ} (hr : 0 < r) :
    B.price (fun i => (coneData h p).scale r (v i)) U =
      r * B.price (fun i => (v i : TangentCone h p)) U := by
  let w := TangentRay.scale h p r.toNNReal ∘ v
  have hm := limit w U
  have he : (fun i => (w i : TangentCone h p)) =
      fun i => (coneData h p).scale r (v i) := by
    funext i
    exact (scaleN_coe h p _ _).symm
  rw [he] at hm
  have l := ((limit v U).comp (Filtration.positive_scale hr)).const_mul r
  refine tendsto_nhds_unique_of_eventuallyEq hm l ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have eq : atScale h p t ∘ w = atScale h p (r*t) ∘ v := by
    funext i
    simp only [Function.comp_apply,w,atScale,TangentRay.scale,NNReal.coe_mul,
      Real.coe_toNNReal _ hr.le]
    congr 1
    ring
  simp only [Function.comp_apply, normalized,eq]
  field_simp

theorem Tangent.hom : Homogeneous (coneData h p) B := by
  intro S _ _ _ v U r hr
  have approx (i : S) :
      ∃ t : ℕ → TangentRay h p, Tendsto (fun n => (t n : TangentCone h p)) atTop (𝓝 (v i)) := by
    obtain ⟨t,ht,hl⟩ := mem_closure_iff_seq_limit.mp
      (Completion.denseRange_coe (v i))
    choose w hw using ht
    exact ⟨w,by simpa only [hw]⟩
  choose w hw using approx
  let z := fun n i => (w i n : TangentCone h p)
  have hl : Tendsto z atTop (𝓝 v) := tendsto_pi_nhds.mpr hw
  have hs : Tendsto (fun n => (coneData h p).scale r ∘ z n)
      atTop (𝓝 ((coneData h p).scale r ∘ v)) :=
    tendsto_pi_nhds.mpr (fun i => ((continuous_scaleN h p r.toNNReal).tendsto _).comp (hw i))
  have hi := (continuous_price B U).continuousAt.tendsto.comp hs
  have hj := ((continuous_price B U).continuousAt.tendsto.comp hl).const_mul r
  exact tendsto_nhds_unique_of_eventuallyEq hi hj
    (Eventually.of_forall fun n => limit.dilate (fun i => w i n) U hr)

end BOne.Axis

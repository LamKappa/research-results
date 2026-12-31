import BOne.AxisRates
import BOne.AxisLift

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Rate comparison for arbitrary finite configurations on return. -/
open TangentCone
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I] [Nonempty I]
  {h : CATZero X} {p : X} {A : Prices.Atlas K X} {B : Prices.Atlas K (TangentCone h p)}

omit [MetricSpace X] in
theorem cost_image {Y : Type} [MetricSpace Y] (C : Prices.Atlas K Y) (S : Finset X)
    [Nonempty S] (w : X → Y) :
    Diagonal.cost C (S.image w) = C.price (fun i : S => w i) 2 := by
  rw [←Diagonal.diagonal]
  congr 1
  ext a
  simp

theorem tr (C : Prices.Atlas K X) {T : ConeData X} (cat : CATZero X) {x : X}
    (hx : Horizontal T x) (S : Finset X) :
    Diagonal.cost C (S.image (T.add cat x)) = Diagonal.cost C S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  let _ : Nonempty S := hs.to_subtype
  rw [cost_image]
  exact (hx.price cat C Subtype.val).trans (by simp [Diagonal.cost,hs])

variable (limit : Tangent h p A B)
include limit

theorem Tangent.line_limit (v : I → X) (U : Tensor K I) :
    Tendsto (fun r : ℝ => r⁻¹ * A.price (fun i => h.segment p (v i) r) U)
      (𝓝[>] 0) (𝓝 (B.price (log h p ∘ v) U)) := by
  refine (limit (TangentRay.log h p ∘ v) U).congr ?_
  intro r
  simp only [normalized,atScale,Function.comp_def,TangentRay.log,NNReal.coe_one,mul_one]

theorem Tangent.lift_price (v : I → X) (U : Tensor K I) :
    B.price (log h p ∘ v) U ≤ A.price v U := by
  apply le_of_tendsto (limit.line_limit v U)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht hu
  have hv : t ∈ Set.Icc (0:ℝ) 1 := ⟨(show 0 < t from ht).le,hu.le⟩
  have hh := A.chord (x:=fun _ : I => p) (y:=v) (z:=fun i => h.segment p (v i) t)
    hv.1 hv.2 (fun i => h.segment_left p (v i) hv) (fun i => h.segment_right p (v i) hv) U
  rw [A.collapsed (fun _ : I => p) (fun _ _ => dist_self _),mul_zero,zero_add] at hh
  exact (inv_mul_le_iff₀ (show 0 < t from ht)).mpr hh

theorem Tangent.contract (T : ConeData X) (S : Finset X) :
    Diagonal.cost B (S.image (send T h p)) ≤ Diagonal.cost A S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [Diagonal.cost]
  let _ : Nonempty S := hs.to_subtype
  rw [cost_image]
  let v := fun i : S => (i:X)
  change B.price ((coneData h p).add (Geom.tangentCAT h p) (axis T h p) ∘
    log h p ∘ v) 2 ≤ _
  rw [(axis_central T h p).price]
  exact (limit.lift_price v 2).trans_eq (by simp [Diagonal.cost,hs,v])

theorem Tangent.set_limit (S : Finset X) (ne : S.Nonempty) :
    Tendsto (fun r : ℝ => r⁻¹ * Diagonal.cost A (S.image (fun x => h.segment p x r)))
      (𝓝[>] 0) (𝓝 (Diagonal.cost B (S.image (log h p)))) := by
  let _ : Nonempty S := ne.to_subtype
  simp only [cost_image]
  exact limit.line_limit Subtype.val 2

end BOne.Axis

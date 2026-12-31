import BOne.AxisPole

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Filter Finset Radial

/-! True one-sided limits for prices along represented rays.
An ultrafilter first selects a simultaneous atlas. Monotonicity of
secants is used to remove the ultrafilter in every scalar test. -/
open TangentCone UniformSpace Spectral
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  [Nonempty I] (h : CATZero X) (p : X) (A : Prices.Atlas K X)

def normalized (v : I → TangentRay h p) (U : Tensor K I) (r : ℝ) :=
  r⁻¹ * A.price (atScale h p r ∘ v) U

theorem scales (v : I → TangentRay h p) (U : Tensor K I) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (he : r ≤ s)
    (hv : ∀ i, s*(v i).weight ≤ (1:ℝ)) :
    normalized h p A v U r ≤ normalized h p A v U s := by
  have hv' (i : I) : r*(v i).weight ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,
    (mul_le_mul_of_nonneg_right he (v i).weight.coe_nonneg).trans (hv i)⟩
  have ht (i : I) : s*(v i).weight ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,hv i⟩
  have hc := A.chord (x:=fun _ => p) (y:=atScale h p s ∘ v) (z:=atScale h p r ∘ v)
    (div_nonneg hr.le hs.le) ((div_le_one hs).mpr he) (fun i => by
      simp only [Function.comp_apply,atScale,h.segment_left p (v i).point (hv' i),
        h.segment_left p (v i).point (ht i)]
      field_simp) (fun i => by
      simp only [Function.comp_apply,atScale,h.segment_dist p (v i).point (hv' i) (ht i),
        h.segment_left p (v i).point (ht i),abs_of_nonpos
          (sub_nonpos.mpr (mul_le_mul_of_nonneg_right he (v i).weight.coe_nonneg))]
      field_simp
      ring) U
  rw [A.collapsed (fun _ : I => p) (fun _ _ => dist_self p),mul_zero,zero_add] at hc
  rw [normalized,normalized,inv_mul_le_iff₀ hr]
  exact hc.trans_eq (by ring)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem right_from_lim {g : ℝ → ℝ} {b : ℝ} {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (hb : Tendsto (fun n => g (shrink n)) l (𝓝 b))
    (hs : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r : ℝ, 0 < r → r ≤ s → g r ≤ g s) :
    Tendsto g (𝓝[>] 0) (𝓝 b) := by
  have ht := shrink_tendsto.mono_left hl
  have hz (s : ℝ) (he : 0 < s) (hm : ∀ r, 0 < r → r ≤ s → g r ≤ g s) : b ≤ g s := by
    apply le_of_tendsto hb
    have h0 := tendsto_nhds_of_tendsto_nhdsWithin ht
    filter_upwards [h0.eventually_le_const he] with n hn using hm _ (shrink_pos n) hn
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin,hs] with s h0 hm using ha.trans_le (hz s h0 hm)
  intro a ha
  obtain ⟨n,hn,hq⟩ := ((ht.eventually hs).and (hb.eventually_lt_const ha)).exists
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (shrink_pos n))] with r hr hu using (hn r hr hu.le).trans_lt hq

def Tangent (B : Prices.Atlas K (TangentCone h p)) :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → TangentRay h p)
    (U : Tensor K S), Tendsto (normalized h p A v U) (𝓝[>] 0)
      (𝓝 (B.price (fun i => (v i : TangentCone h p)) U))

theorem choose : ∃ B, Tangent h p A B := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let w (n) := atScale h p (shrink n)
  let s (n) := (shrink n)⁻¹
  have hs (n) : 0 ≤ s n := inv_nonneg.mpr (shrink_pos n).le
  have hd (a b : TangentRay h p) :
      Tendsto (fun n => s n * dist (w n a) (w n b)) (l : Filter ℕ) (𝓝 (dist a b)) := by
    have hh := approxDist_tendsto h p a b
    unfold approxDist at hh
    simpa only [div_eq_inv_mul] using hh.mono_left (Ultrafilter.of_le _)
  obtain ⟨R,hR⟩ := Prices.Atlas.scaled_limit l (fun _ => X) (fun _ => A) w s hs hd
  obtain ⟨B,hB⟩ := R.dense (fun x => (x : TangentCone h p))
    (Isometry.of_dist_eq Completion.dist_eq) Completion.denseRange_coe
  refine ⟨B,?_⟩
  intro S _ _ _ v U
  change Tendsto _ _ (𝓝 (B.price ((fun x : TangentRay h p => (x : TangentCone h p)) ∘ v) U))
  rw [hB S v]
  apply right_from_lim (l:=l) (Ultrafilter.of_le _) (hR v U)
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, s*(v i).weight ≤ (1:ℝ) :=
    eventually_all.mpr fun i => (ht.mul_const _).eventually_le_const (by simp)
  filter_upwards [hu,self_mem_nhdsWithin] with s he hs r hr hle using
    scales h p A v U hr hs hle he

end BOne.Axis

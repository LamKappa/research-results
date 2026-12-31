import BOne.AxisShift

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Upper approximation by a fixed contraction, then by the infimum
over contraction lengths. -/
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    (A : Prices.Atlas K X) {S : Finset X} {x y : X}

theorem inc_list {I R : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {l : Filter R} (v : R → I → X) (w : I → X) (u : X)
    (hl : ∀ i, Tendsto (fun r => v r i) l (𝓝 (w i))) :
    Tendsto (fun r => inc A (univ.image (v r)) u) l (𝓝 (inc A (univ.image w) u)) := by
  have hk : Tendsto (fun r i => (i : Option I).elim u (v r)) l (𝓝 (fun i => i.elim u w)) := by
    apply tendsto_pi_nhds.mpr
    rintro (_|i)
    · exact tendsto_const_nhds
    exact hl i
  simp only [inc_image]
  exact (((continuous_price A 2).continuousAt.tendsto.comp hk).sub
    ((continuous_price A 2).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hl)))

omit [MetricSpace X] in
theorem two_list (S : Finset X) (u v : X) (y : X → X) :
    insert u (insert v (S.image y)) =
    univ.image (fun i : Option (Option S) => i.elim u (fun a => a.elim v (fun z => y (z:X)))) := by
  ext a
  simp [Option.exists,eq_comm]

theorem moved_lim (hy : Horizontal T y) (hs : T.vertex ∈ S) (x z : X)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t => inc A (moved T h S y z t b b) x) (𝓝[>] 0)
      (𝓝 (inc A ((insert z S).image (T.scale b)) x)) := by
  let v (t : ℝ) (i : Option (Option S)) :=
    i.elim T.vertex (fun a => a.elim (T.scale b z)
      (fun q => T.scale b (T.add h (T.scale t y) (q:X))))
  let w (i : Option (Option S)) :=
    i.elim T.vertex (fun a => a.elim (T.scale b z) (fun q => T.scale b q))
  have he : univ.image w = (insert z S).image (T.scale b) := by
    rw [show univ.image w = _ from (two_list S T.vertex (T.scale b z) (T.scale b)).symm,image_insert]
    apply insert_eq_of_mem
    have hm := mem_image_of_mem (T.scale b) hs
    rw [T.scale_vertex hb.le] at hm
    exact mem_insert_of_mem hm
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl (i) : Tendsto (fun t => v t i) (𝓝[>] 0) (𝓝 (w i)) := by
    rcases i with _|(_|q)
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    apply tendsto_iff_dist_tendsto_zero.mpr
    have lim := (ht.mul_const (dist T.vertex y)).const_mul b
    rw [zero_mul,mul_zero] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t h0
    have h0 : 0 < t := h0
    change b*(t*dist T.vertex y) = dist (T.scale b (T.add h (T.scale t y) (q:X))) (T.scale b q)
    rw [distance T hb.le,dist_comm _ (q:X),(hy.mul h0.le).join h,length T h0.le]
  have k := inc_list A v w x hl
  rw [he] at k
  exact k.congr fun t => by rw [moved,image_image,two_list];rfl

theorem short_lim (disc : Disciplined A) (hom : Homogeneous T A) (hs : T.vertex ∈ S)
    (hy : Horizontal T y) (hm : y ∈ S) (x z : X) :
    Tendsto (fun t => inc A (short T h S y z t) x) (𝓝[>] 0)
      (𝓝 (J A T (insert z S) x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht using
      ha.trans_le (short_lower h A disc hom hs hm _ _ ht)
  intro a ha
  obtain ⟨_,⟨b,hb,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (Set.Nonempty.image (fun t : ℝ => inc A ((insert z S).image (T.scale t)) x)
      Set.nonempty_Ioi) ha
  have hb : 0 < b := hb
  have lim := moved_lim h A hy hs x z hb
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), b ≤ t⁻¹ := tendsto_inv_nhdsGT_zero.eventually
    (eventually_ge_atTop b)
  filter_upwards [self_mem_nhdsWithin,lim.eventually_lt_const he,h1,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht lt ht' hu
  have ht : 0 < t := ht
  apply lt_of_le_of_lt _ lt
  apply diminish A disc (insert_nonempty ..)
  intro w hw
  have hv : T.vertex ∈ short T h S y z t := mem_insert_self ..
  rcases mem_insert.mp hw with rfl|hw
  · exact Reach.of_mem hv
  rcases mem_insert.mp hw with rfl|hw
  · exact Reach.scaled T hv (mem_insert_of_mem (mem_insert_self ..)) (by positivity) hb ht'
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
  have hu : t < 1 := hu
  have h3 : t^3 ≤ t := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le hu.le (n:=2)) ht.le]
  exact Reach.scaled T hv (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hq)))
    (by positivity) hb (ht'.trans (inv_anti₀ (by positivity) h3))

end BOne.Axis

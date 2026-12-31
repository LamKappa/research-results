import BOne.GainChoice
import BOne.GainArc

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! The minimizers encode the superlevel lengths, including endpoint
ties. For positive thresholds every minimizer dominates the claimed
displacement. -/
variable {f : ℝ → ℝ} {p c t B l : ℝ}

theorem test_slope (L : Leg f) (hp : 0 < p)
    (eq : c^2*slopeR f p⁻¹ = p^2) (ht : t ≤ 1)
    (h : Chosen f p c B t l) :
    t*(p+l)^2 ≤ c^2*slopeR f (p+l)⁻¹ := by
  rcases h.1.1.eq_or_lt with e|e
  · rw [←e,add_zero,eq]
    exact mul_le_of_le_one_left (sq_nonneg _) ht
  let z := p+l
  have hz : 0 < z := add_pos hp e
  have H : Tendsto (fun v : ℝ => (1+z*v)) (𝓝[>] 0) (𝓝 1) := by
    have hl : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using (hl.const_mul z).const_add 1
  have hi := (tendsto_const_nhds (x:=t*z^2)).div H (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at hi
  refine le_of_tendsto_of_tendsto hi ((L.limit (inv_pos.mpr hz).le).const_mul (c^2)) ?_
  have he : 0 < p⁻¹-z⁻¹ := sub_pos.mpr (inv_strictAnti₀ hp (show p < z by
    unfold z;linarith))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)]
    with v hv h1
  have hv : 0 < v := hv
  have h2 : z⁻¹+v < p⁻¹ := by linarith only [show v < p⁻¹-z⁻¹ from h1]
  let u := (z⁻¹+v)⁻¹
  have h3 : p ≤ u := by
    exact (inv_inv p).symm.le.trans (inv_anti₀ (by positivity) h2.le)
  have h4 : u ≤ z := (inv_anti₀ (inv_pos.mpr hz) (le_add_of_nonneg_right hv.le)).trans_eq
    (inv_inv _)
  have hw := h.2 (u-p) ⟨sub_nonneg.mpr h3,by
    unfold z at h4
    linarith [h.1.2]⟩
  have hu : p+(u-p) = u := by ring
  have hh : z-u = v*z^2/(1+z*v) := by
    unfold u
    field_simp
    ring
  change c^2*value f z+t*l ≤ c^2*value f (p+(u-p))+t*(u-p) at hw
  rw [hu,value,value,show u⁻¹=z⁻¹+v by unfold u;rw [inv_inv]] at hw
  change t*z^2/(1+z*v) ≤ c^2*sec f z⁻¹ v
  rw [sec,←mul_div_assoc,le_div_iff₀ hv]
  rw [show t*z^2/(1+z*v)*v = t*(z-u) by rw [hh];ring]
  have ez : z=p+l := rfl
  linarith only [hw,congrArg (fun r => t*r) ez]

theorem best_unit (L : Leg f) (hp : 0 < p)
    (eq : c^2*slopeR f p⁻¹ = p^2) (hB : 0 ≤ B) :
    Chosen f p c B 1 0 := by
  refine ⟨⟨le_rfl,hB⟩,?_⟩
  intro l hl
  rcases hl.1.eq_or_lt with e|e
  · rw [←e]
  have hd : 0 < p⁻¹ - (p+l)⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ hp (show p < p+l by linarith))
  have hh := (div_le_iff₀ hd).mp (L.after (inv_pos.mpr (add_pos hp e)).le
    (sub_pos.mp hd))
  rw [show (p+l)⁻¹+(p⁻¹-(p+l)⁻¹)=p⁻¹ by ring] at hh
  have hub := mul_le_mul_of_nonneg_left hh (sq_nonneg c)
  rw [←mul_assoc,eq] at hub
  have he : p^2*(p⁻¹-(p+l)⁻¹)=l-l^2/(p+l) := by field_simp;ring
  rw [he] at hub
  unfold cost value
  rw [add_zero]
  linarith only [hub,show 0 ≤ l^2/(p+l) by positivity]

end BOne.Gain

import BOne.GainBBL

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! Reciprocal convexity on the positive domain. -/

variable {r s u v c e p q : ℝ}

theorem calibrate {f : ℝ → ℝ} (L : Leg f) (hp : 0 < p) (h : 0 < value f p) :
    ∃ c : ℝ, 0 < c ∧ c^2*slopeR f p⁻¹=p^2 := by
  have hq := (mul_pos h hp).trans_le (L.val_bounds hp).2.2
  refine ⟨Real.sqrt (p^2/slopeR f p⁻¹),by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hq.ne']

theorem cs (hr : 0 < r) (hs : 0 < s) (hv : v ∈ Icc (0:ℝ) 1) (c e : ℝ) :
    (mix c e v)^2 ≤ mix (c^2*r) (e^2*s) v * mix r⁻¹ s⁻¹ v := by
  have h0 := hv.1
  have h1 := sub_nonneg.mpr hv.2
  have eq : mix (c^2*r) (e^2*s) v * mix r⁻¹ s⁻¹ v - (mix c e v)^2 =
      v*(1-v)*(c*r-e*s)^2/(r*s) := by
    unfold mix
    field_simp
    ring
  rw [←sub_nonneg,eq]
  positivity

theorem reciprocal {F G H : ℝ → ℝ} (lf : Leg F) (lg : Leg G) (lh : Leg H)
    (hv : v ∈ Icc (0:ℝ) 1) (ht : MixSlope F G H v)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < value F p) (hs : 0 < value G q) :
    0 < value H (mix p q v) ∧
    (value H (mix p q v))⁻¹ ≤ mix (value F p)⁻¹ (value G q)⁻¹ v := by
  obtain ⟨c,hc,ef⟩ := calibrate lf hp hr
  obtain ⟨e,he,eg⟩ := calibrate lg hq hs
  have h := bbl lf lg lh hv ht hp hq hc he ef eg
  have h1 := mix_pos (mul_pos (sq_pos_of_pos hc) hr) (mul_pos (sq_pos_of_pos he) hs) hv
  have h2 := sq_pos_of_pos (mix_pos hc he hv)
  have hu := pos_of_mul_pos_right (h1.trans_le h) h2.le
  have h3 := mix_pos (inv_pos.mpr hr) (inv_pos.mpr hs) hv
  have hd := (cs hr hs hv c e).trans (mul_le_mul_of_nonneg_right h h3.le)
  refine ⟨hu,?_⟩
  rw [←one_div,div_le_iff₀ hu]
  exact (le_of_mul_le_mul_left
    (show (mix c e v)^2*1 ≤ (mix c e v)^2*(mix (value F p)⁻¹ (value G q)⁻¹ v *
       value H (mix p q v)) by rw [mul_one,mul_comm _ (value H _),←mul_assoc];exact hd) h2)

theorem sandwich (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : v ∈ Icc (0:ℝ) 1)
    (h : u⁻¹ ≤ mix r⁻¹ s⁻¹ v) : min r s ≤ u := by
  have ht : 0 < min r s := lt_min hr hs
  have h1 : r⁻¹ ≤ (min r s)⁻¹ := inv_anti₀ ht (min_le_left _ _)
  have h2 : s⁻¹ ≤ (min r s)⁻¹ := inv_anti₀ ht (min_le_right _ _)
  apply (inv_le_inv₀ hu ht).mp
  unfold mix at h
  linarith only [h,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hv.2),
    mul_le_mul_of_nonneg_left h2 hv.1]

end BOne.Gain

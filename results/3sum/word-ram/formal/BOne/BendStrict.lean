import BOne.BendStable
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! A strict two-sided increase follows from the exact first and
second derivatives, with no uniform lower bound on the step size. -/
variable {d p q k t T U a b x y ε : ℝ}

theorem strict_local {f g : ℝ → ℝ} (hf : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt f (g x) x)
    (h0 : g 0=0) (hg : HasDerivAt g d 0) (hd : 0 < d) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f 0 < f x ∧ f 0 < f (-x) := by
  have hs : ∀ᶠ x in 𝓝 (0:ℝ), x ≠ 0 → 0 < x⁻¹ * g x := by
    have he := hg.tendsto_slope_zero.eventually (lt_mem_nhds hd)
    have hh := eventually_nhdsWithin_iff.mp he
    filter_upwards [hh] with x hx hn
    simpa only [zero_add,h0,sub_zero,smul_eq_mul] using hx hn
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.and hs)
  have hi (x : ℝ) (hx : -r ≤ x) (hx' : x ≤ r) :
      HasDerivAt f (g x) x ∧ (x ≠ 0 → 0 < x⁻¹ * g x) :=
    h (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le];exact ⟨hx,hx'⟩)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with x hx he
  change 0 < x at hx
  change x < r at he
  have h1 (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt f (g t) t :=
    (hi t ((neg_nonpos.mpr hr.le).trans ht.1) (ht.2.trans he.le)).1
  have h2 (t : ℝ) (ht : t ∈ Icc (-x) 0) : HasDerivAt f (g t) t :=
    (hi t ((neg_le_neg he.le).trans ht.1) (ht.2.trans hr.le)).1
  constructor
  · obtain ⟨t,ht,hq⟩ := exists_hasDerivAt_eq_slope f g hx
      (fun u hu => (h1 u hu).continuousAt.continuousWithinAt)
      (fun u hu => h1 u (Ioo_subset_Icc_self hu))
    have h3 := (hi t ((neg_nonpos.mpr hr.le).trans ht.1.le) (ht.2.le.trans he.le)).2 ht.1.ne'
    have h4 := pos_of_mul_pos_right h3 (inv_nonneg.mpr ht.1.le)
    rw [hq,sub_zero,lt_div_iff₀ hx,zero_mul] at h4
    exact sub_pos.mp h4
  obtain ⟨t,ht,hq⟩ := exists_hasDerivAt_eq_slope f g (neg_lt_zero.mpr hx)
    (fun u hu => (h2 u hu).continuousAt.continuousWithinAt)
    (fun u hu => h2 u (Ioo_subset_Icc_self hu))
  have h3 := (hi t ((neg_le_neg he.le).trans ht.1.le) (ht.2.le.trans hr.le)).2 ht.2.ne
  have h4 : g t < 0 := by
    by_contra! h'
    exact h3.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le) h')
  rw [hq,zero_sub,neg_neg,div_neg_iff] at h4
  exact sub_neg.mp (h4.resolve_left (fun e => hx.not_gt e.2)).1

theorem actual_steps (w : Window p q T U)
    (he : rate d p q k T U ε=0) (ha : 0 < accel d p q k T U ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), price d p q k T U ε < price d (p-k*x) (q+x) k T U ε ∧
      price d p q k T U ε < price d (p-k*(-x)) (q+ -x) k T U ε := by
  have hm : 0 < p-k*0 := by simpa using w.hp
  have hv := rate_diff d q ε hm w.Tspan w.Uspan
  have hs : ∀ᶠ x : ℝ in 𝓝 0, 0 < p-k*x :=
    (show Continuous (fun x : ℝ => p-k*x) by fun_prop).continuousAt.eventually (lt_mem_nhds hm)
  have ht := strict_local (f:=fun u => price d (p-k*u) (q+u) k T U ε)
    (g:=fun u => rate d (p-k*u) (q+u) k T U ε)
    (hs.mono fun _ h => price_diff d q ε h w.Tspan w.Uspan)
    (by simpa only [mul_zero,sub_zero,add_zero] using he)
    hv (by simpa only [mul_zero,sub_zero,add_zero] using ha)
  simpa only [mul_zero,sub_zero,add_zero] using ht

end BOne.Bend

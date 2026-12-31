import BOne.GainSum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! One-dimensional Borell–Brascamp–Lieb step for anchored inverse
radius slopes. Finite cutoffs are removed using the transport bound. -/

def threshold (f : ℝ → ℝ) (p c t : ℝ) :=
  t*p^2 ≤ c^2*slopeR f p⁻¹

def MixSlope (F G H : ℝ → ℝ) (v : ℝ) :=
  ∀ p q c e t : ℝ, 0 < p → 0 < q → 0 < c → 0 < e → 0 < t →
    threshold F p c t → threshold G q e t →
    threshold H (mix p q v) (mix c e v) t

variable {F G H : ℝ → ℝ} {p q c e v : ℝ} (lf : Leg F) (lg : Leg G) (lh : Leg H)
    (hv : v ∈ Icc (0:ℝ) 1) (hs : MixSlope F G H v)
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (he : 0 < e)
    (ef : c^2*slopeR F p⁻¹=p^2) (eg : e^2*slopeR G q⁻¹=q^2)

include lf lg lh hv hs hp hq hc he ef eg
theorem bounded_bbl {B : ℝ} (hB : 0 < B) :
    mix (c^2*value F p) (e^2*value G q) v ≤
    (mix c e v)^2*value H (mix p q v) + mix (c^2/B) (e^2/B) v := by
  have hP := mix_pos hp hq hv
  obtain ⟨U⟩ := Graph.exists_graph lf hp c hB.le
  obtain ⟨V⟩ := Graph.exists_graph lg hq e hB.le
  obtain ⟨W⟩ := Graph.exists_graph lh hP (mix c e v) hB.le
  have ho (t) (ht : t ∈ Ioc (0:ℝ) 1) :
      mix (U.arm t) (V.arm t) v ≤ W.arm t := by
    obtain ⟨u0,ub⟩ := (U.min t).1
    obtain ⟨v0,vb⟩ := (V.min t).1
    have hle : mix (U.arm t) (V.arm t) v ∈ Icc 0 B := by
      unfold mix
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) u0) (mul_nonneg hv.1 v0)
      linarith only [mul_le_mul_of_nonneg_left ub (sub_nonneg.mpr hv.2),
        mul_le_mul_of_nonneg_left vb hv.1]
    have hm := hs _ _ c e t (add_pos_of_pos_of_nonneg hp u0) (add_pos_of_pos_of_nonneg hq v0)
      hc he ht.1 (test_slope lf hp ef ht.2 (U.min t)) (test_slope lg hq eg ht.2 (V.min t))
    rw [show mix (p+U.arm t) (q+V.arm t) v = mix p q v + mix (U.arm t) (V.arm t) v by
      unfold mix;ring] at hm
    exact lh.at_least hP (W.min t) ht.1 hle hm
  have r := compare_sums (support_mix U.supports V.supports hv) W.supports ho
  rw [U.unit_eq lf hp ef hB.le,V.unit_eq lg hq eg hB.le] at r
  have hb : mix (U.price 0) (V.price 0) v ≤ mix (c^2/B) (e^2/B) v :=
    add_le_add (mul_le_mul_of_nonneg_left (U.start_bounds lf hp hB).2 (sub_nonneg.mpr hv.2))
      (mul_le_mul_of_nonneg_left (V.start_bounds lg hq hB).2 hv.1)
  linarith only [hb,r,(W.start_bounds lh hP hB).1,W.unit hB.le]

theorem bbl :
    mix (c^2*value F p) (e^2*value G q) v ≤ (mix c e v)^2 * value H (mix p q v) := by
  have lim : Tendsto (fun B : ℝ => mix (c^2/B) (e^2/B) v) atTop (𝓝 0) := by
    have l (r : ℝ) : Tendsto (fun B => r/B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mix,mul_zero,zero_add] using
      ((l (c^2)).const_mul (1-v)).add ((l (e^2)).const_mul v)
  have e0 := lim.const_add ((mix c e v)^2 * value H (mix p q v))
  rw [add_zero] at e0
  apply ge_of_tendsto e0
  filter_upwards [eventually_gt_atTop 0] with B hB using
    bounded_bbl lf lg lh hv hs hp hq hc he ef eg hB

end BOne.Gain

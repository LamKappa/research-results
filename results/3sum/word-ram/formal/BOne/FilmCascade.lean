import OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile.Pairing

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Passing from a small pivot to a finite averaging inequality.
A lower growth bound improves by iteration if the limiting inequality
fails. This avoids assuming that the normalized profile has a limit. -/
open Filter Topology
variable {J : Type} [Fintype J]

theorem positive_scale {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t : ℝ => z*t) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa only [mul_zero] using ht.const_mul z,
    by filter_upwards [self_mem_nhdsWithin] with t h using mul_pos hz h⟩

theorem cascade {A c C : ℝ} (hA : 0 < A) (hc : 0 < c)
    (H : ℝ → ℝ) (hH : ∀ t, 0 < t → t ≤ 1 → c ≤ H t ∧ H t ≤ C)
    (z : J → ℝ) (hz : ∀ j, 0 < z j)
    (w : J → ℝ → ℝ) (v : J → ℝ)
    (lim : ∀ j, Tendsto (w j) (𝓝[>] 0) (𝓝 (v j)))
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), (∀ j, 0 ≤ w j t) ∧
      ∑ j, w j t * H (z j*t) ≤ A * H t) : ∑ j, v j ≤ A := by
  by_contra! bad
  obtain ⟨r,hr,hb⟩ := exists_between ((one_lt_div hA).mpr bad)
  have hv := tendsto_finsetSum univ (fun j _ => lim j)
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), r*A < ∑ j, w j t :=
    hv.eventually_const_lt ((lt_div_iff₀ hA).mp hb)
  have init : ∀ᶠ t in 𝓝[>] (0:ℝ), c ≤ H t ∧ H t ≤ C := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t ht h1 using hH t ht (le_of_lt h1)
  have more (k : ℕ) : ∀ᶠ t in 𝓝[>] (0:ℝ), r^k*c ≤ H t := by
    induction k with
    | zero => simpa using init.mono (fun t ht => ht.1)
    | succ k ih =>
      have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, r^k*c ≤ H (z j*t) :=
        eventually_all.mpr fun j => (positive_scale (hz j)).eventually ih
      filter_upwards [all,h,hs] with t h1 h2 h3
      apply le_of_mul_le_mul_left _ hA
      have hr' := zero_lt_one.trans hr
      calc
        A * (r^(k+1)*c) = (r*A)*(r^k*c) := by ring
        _ ≤ (∑ j, w j t)*(r^k*c) := mul_le_mul_of_nonneg_right h3.le (by positivity)
        _ = ∑ j, w j t*(r^k*c) := sum_mul ..
        _ ≤ ∑ j, w j t*H (z j*t) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (h2.1 j)
        _ ≤ A * H t := h2.2
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/c) hr
  obtain ⟨t,h1,h2⟩ := (init.and (more k)).exists
  exact ((div_lt_iff₀ hc).mp hk).not_ge (h2.trans h1.2)

end BOne.Filtration

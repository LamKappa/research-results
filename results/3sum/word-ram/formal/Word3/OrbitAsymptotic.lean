import Word3.OrbitFixed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The polynomial overhead of an exact block is subexponential uniformly
as k grows with p fixed. Both moment bounds hold for the very same table. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Orbit
open Filter Topology

def M (k : ℕ) : ℝ := 640000 * (k:ℝ)

private theorem absorb (C : ℝ) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * (k:ℝ)^d ≤ (2:ℝ) ^ (ε * M k) := by
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt d
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (show 0 < ε*640000 by positivity))).const_mul C
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (ge_mem_nhds zero_lt_one)] with k hk
  unfold M
  rw [←mul_assoc, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [←mul_div_assoc,div_le_one (by positivity)] at hk
  exact hk

theorem absorb_costs (p : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 3 * overhead k ≤ (2:ℝ)^(ε * M k) ∧
      ((factor p * coverLog p k : ℕ):ℝ) ≤ (2:ℝ)^(ε * M k) ∧
      5120000 * (p:ℝ)^4 ≤ (2:ℝ)^(ε * M k) := by
  let c := Nat.clog 2 (p^6)
  filter_upwards [eventually_ge_atTop 1,absorb (3*((192633:ℝ)^14+2)) 14 he,
    absorb ((factor p:ℝ)*(809856 + c + 1)) 1 he,absorb (5120000*(p:ℝ)^4) 0 he]
    with k hk h1 h2 h3
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨le_trans ?_ h1, le_trans ?_ h2,by simpa using h3⟩
  · have ha : 192632*(k:ℝ)+1 ≤ 192633*k := by linarith only [hk']
    have hb := pow_le_pow_left₀ (by positivity) ha 14
    rw [mul_pow] at hb
    unfold overhead
    linarith only [hb, one_le_pow₀ (n:=14) hk']
  · unfold coverLog
    push_cast
    rw [pow_one,mul_assoc (factor p:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change 809856 * (k:ℝ) + c + 1 ≤ (809856 + c + 1)*(k:ℝ)
    linarith only [hk',mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) c)]

theorem exact_forward_rate (k : ℕ) :
    (5/2:ℝ)^(192632*k) ≤ (2:ℝ)^(((331/1000)*(120395/100000)) * M k) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 250 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply (forward_rate (192632*k)).trans_eq
  rw [←Real.rpow_natCast]
  congr 1
  unfold M
  push_cast
  ring

variable {p k : ℕ} [Fact p.Prime]

structure Rates (ε : ℝ) (b : Fixed p k) : Prop where
  inverse : moment (1/2) b.design ≤ (2:ℝ)^((ε - 26545/100000) * M k)
  forward : moment 2 b.design ≤ (2:ℝ)^((ε + (331/1000)*(120395/100000)) * M k)
  batches : (b.batches : ℝ) ≤ (2:ℝ)^(ε * M k)
  reps : ∀ h, ((Word3.Orbit.reps p b.common b.design.1
    (capacity (HeaderSpace p k) (RowEnd p k) (SourceEnd p k)) h).card : ℝ) ≤
      (2:ℝ)^((ε + 62095/100000) * M k)

/-- One uniform k threshold suffices for all four costs. In particular the
choice of a translation schedule cannot change either moment. -/
theorem eventual_rates {ε : ℝ} (he : 0 < ε) (hp : 4 < p) :
    ∀ᶠ k : ℕ in atTop, ∃ b : Fixed p k, Certified p b ∧ Rates ε b := by
  filter_upwards [eventually_ge_atTop 512,absorb_costs p he] with k hk h
  obtain ⟨b,hb⟩ := fixed_block hp hk
  refine ⟨b,hb,?_,?_,?_,?_⟩
  · rw [sub_mul,Real.rpow_sub (by norm_num : (0:ℝ)<2),
      show 26545/100000 * M k = ((169888*k:ℕ):ℝ) by unfold M; push_cast; ring,
      Real.rpow_natCast]
    apply hb.design.2.1.trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right h.1 (by positivity)
  · rw [add_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine hb.design.2.2.trans ?_
    rw [←mul_assoc]
    exact mul_le_mul h.1 (exact_forward_rate k) (by positivity) (by positivity)
  · exact (Nat.cast_le.mpr hb.batch_bound).trans h.2.1
  · intro a
    rw [add_mul,Real.rpow_add (by norm_num : (0:ℝ)<2),
      show 62095/100000 * M k = ((397408*k:ℕ):ℝ) by unfold M; push_cast; ring,Real.rpow_natCast]
    refine (Nat.cast_le.mpr (hb.reps_bound a)).trans ?_
    unfold repMax
    push_cast
    exact mul_le_mul_of_nonneg_right h.2.2 (by positivity)

end Word3.Orbit

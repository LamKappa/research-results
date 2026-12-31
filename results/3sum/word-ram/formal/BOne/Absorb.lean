import BOne.Sizes

/-! Explicit non-asymptotic slack for the fixed local tables. -/
namespace BOne.Seven
open Filter Topology

theorem binary_absorb (c d : ℕ) :
    ∀ᶠ k : ℕ in atTop, c*k^d ≤ 2^k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1:ℝ) < 2)).const_mul (c:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with k hk
  rw [←mul_div_assoc,div_le_one (by positivity)] at hk
  exact_mod_cast hk

theorem overhead_small : ∀ᶠ k : ℕ in atTop, overhead k ≤ 2^k := by
  filter_upwards [eventually_ge_atTop 1,binary_absorb (6*(width+1)^56) 56] with k hk hc
  have h : width*k+1 ≤ (width+1)*k := by rw [Nat.add_mul,one_mul];omega
  have b := Nat.pow_le_pow_left h 56
  rw [mul_pow] at b
  unfold overhead
  rw [mul_assoc] at hc
  have h1 := Nat.one_le_pow 56 _ hk
  have h2 : 0 < (width+1)^56 * k^56 := Nat.mul_pos (by positivity) (by omega)
  omega

structure Slack (J k : ℕ) : Prop where
  large : 3*J ≤ k
  histogram : overhead k ≤ 2^k
  flag : 3*(J+2) ≤ 2^k
  tables : (J+1)^4 ≤ 2^k

theorem eventual_slack (J : ℕ) : ∀ᶠ k : ℕ in atTop, Slack J k := by
  filter_upwards [eventually_ge_atTop (3*J),overhead_small,binary_absorb (3*(J+2)) 0,
    binary_absorb ((J+1)^4) 0] with k hi ho hf hh
  exact ⟨hi,ho,by simpa using hf,by simpa using hh⟩

theorem eventual_digit_slack (J p : ℕ) (hp : 1 < p) :
    ∀ᶠ m : ℕ in atTop, Slack J (length p m) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventual_slack J)
  filter_upwards [eventually_ge_atTop b] with m hm
  exact hb _ (hm.trans (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide) hp)))

end BOne.Seven

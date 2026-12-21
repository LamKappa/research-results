import Word3.OrbitLocal

/-! Conversion of the integer moment certificates to exact real bounds. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators

def lowRate (a : Mask) : ℝ := (numerator a : ℝ) / ((8 * 192632 * lowTilt a : ℕ) : ℝ)

private theorem asReal_low (a b : Mask) (r : Slot) :
    (low8 a b r : ℝ) = 8 * (1/2:ℝ)^cross a b r := by
  have hh : (low8 a b r:ℝ) * 2 ^ cross a b r = 8 := by exact_mod_cast low8_eq a b r
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,eq_div_iff (by positivity)]
  exact hh

theorem same_low_avg (a : Mask) : (𝔼 r : Slot, (1/2:ℝ) ^ cross a a r) ≤ 5/8 := by
  have hh : (∑ r : Slot,(low8 a a r : ℝ)) = 20 := by exact_mod_cast same_low a
  simp only [asReal_low,← mul_sum] at hh
  rw [Fintype.expect_eq_sum_div_card,card_slot]
  norm_num
  linarith only [hh]

theorem same_high_avg (a : Mask) : (𝔼 r : Slot, (2:ℝ) ^ cross a a r) ≤ 5/2 := by
  have hh : (∑ r : Slot,(2:ℝ) ^ cross a a r) ≤ 10 := by exact_mod_cast same_high a
  rw [Fintype.expect_eq_sum_div_card,card_slot]
  norm_num
  linarith only [hh]

theorem low_avg (a : Mask) (r : Slot) :
    (∑ b : Mask, (perMask b : ℝ) * (1/2:ℝ)^cross a b r * lowTilt b) ≤
      192632 * lowRate a * lowTilt a := by
  have hh : (∑ b : Mask, (perMask b : ℝ) * low8 a b r * lowTilt b) = numerator a := by
    exact_mod_cast different_low a r
  have ht : 0 < (lowTilt a : ℝ) := Nat.cast_pos.mpr (lowTilt_pos a)
  unfold lowRate
  push_cast
  rw [← hh, mul_div_assoc',div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [sum_mul,mul_sum,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro b _
  rw [asReal_low]
  ring

theorem high_avg (a : Mask) (r : Slot) :
    (∑ b : Mask, (perMask b : ℝ) * (2:ℝ)^cross a b r * highTilt b) ≤
      192632 * (5/2) * (highTilt a:ℝ) := by
  have hh : 2 * (∑ b : Mask, (perMask b : ℝ) * 2^cross a b r * highTilt b)
      ≤ 5 * 192632 * (highTilt a : ℝ) := by exact_mod_cast different_high a r
  linarith only [hh]

set_option exponentiation.threshold 200000 in
private theorem unit_low :
    ((numerator1:ℝ)/((8*192632*446:ℕ):ℝ)) ^ 127412 *
    ((numerator2:ℝ)/((8*192632*667:ℕ):ℝ)) ^ 9408 *
    ((numerator3:ℝ)/((8*192632*1000:ℕ):ℝ)) ^ 55812 ≤ 1 / 2 ^ 169888 := by
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast different_bound_nat

theorem distinct_saving (k : ℕ) :
    (∏ a : Mask, lowRate a ^ counts k a) ≤ 1 / (2:ℝ) ^ (169888*k) := by
  have he : lowRate = bySize
      ((numerator1:ℝ)/((8*192632*446:ℕ):ℝ))
      ((numerator2:ℝ)/((8*192632*667:ℕ):ℝ))
      ((numerator3:ℝ)/((8*192632*1000:ℕ):ℝ)) := by
    funext a
    rcases a with _ | (_|_) <;> rfl
  rw [he,prod_counts,pow_mul,pow_mul,pow_mul,←mul_pow,←mul_pow,pow_mul]
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) unit_low k

theorem same_saving (k : ℕ) : (5/8:ℝ) ^ (192632*k) ≤ 1 / 2 ^ (130560*k) := by
  have hh : (5/8:ℝ) ^ 48158 ≤ 1 / 2 ^ 32640 := by
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast same_bound_nat
  rw [show 192632*k = 48158*(4*k) by ring,show 130560*k = 32640*(4*k) by ring,
      pow_mul,pow_mul (2:ℝ) 32640 (4*k)]
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) hh (4*k)

set_option exponentiation.threshold 1024 in
theorem forward_rate (N : ℕ) : ((5/2:ℝ)^N)^250 ≤ 2^(331*N) := by
  have hh : (5/2:ℝ)^250 ≤ 2^331 := by
    rw [div_pow,div_le_iff₀ (by positivity),←pow_add,add_comm 331 250]
    exact_mod_cast high_bound_nat
  rw [←pow_mul,Nat.mul_comm N 250,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hh N

theorem nonfree_rate {k : ℕ} (hk : 0 < k) :
    (2:ℝ)^(130560*k) * (7/16)^(192632*k) ≤ 1/15360000 := by
  have hh : (2:ℝ)^130560 * (7/16)^192632 ≤ 1/15360000 := by
    rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,mul_comm _ 15360000,←mul_assoc]
    exact_mod_cast free_bound_nat
  rw [pow_mul,pow_mul,← mul_pow]
  exact (pow_le_of_le_one (by positivity) (hh.trans (by norm_num)) hk.ne').trans hh

end Word3.Orbit

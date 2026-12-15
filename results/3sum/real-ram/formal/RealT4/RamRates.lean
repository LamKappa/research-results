import RealT4.Span
import RealT4.RateImports

/-! Converting the finite clocks to natural-logarithm bounds. All logarithms,
roots and powers in this file are for analysis, never machine operations. -/
noncomputable section
namespace RealT4.Rates
open Real

/-- For positive n, the first factor is n to the real power a/d. -/
def rate (a d : ℕ) (C : ℝ) (n : ℕ) :=
  exp ((a : ℝ) / d * log n) * exp (C * √(log n))

private theorem dyadic {n : ℕ} (hn : 0 < n) : (n.log2 : ℝ) * log 2 ≤ log n := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.log2_self_le hn.ne')

/-- A single constant works even for the two exceptional input sizes. -/
theorem words : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (bits n : ℝ) + 1 ≤ C * log ((n : ℝ) + 2) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨3 / log 2, by positivity, fun n => ?_⟩
  have h : (bits n : ℝ) ≤ bits (n+2) := by exact_mod_cast bits_mono (Nat.le_add_right n 2)
  have l : log 2 ≤ log ((n : ℝ) + 2) := log_le_log (by norm_num) (by simp)
  have e := dyadic (n := n+2) (by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_left h 1) hp.le) ?_
  unfold bits
  push_cast at e ⊢
  linarith

private theorem log_bounds {n : ℕ} (hn : 2 ≤ n) :
    log 2 ≤ √(log n) ∧ log (slack n : ℝ) ≤ 2 * √(log n) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hl : (log 2)^2 ≤ log 2 := by
    have h1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    nlinarith
  have h2 : log 2 ≤ √(log n) :=
    le_sqrt_of_sq_le (hl.trans (log_le_log (by norm_num) (by exact_mod_cast hn)))
  have h3 : (n.log2.sqrt : ℝ) * log 2 ≤ √(log n) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul (by exact_mod_cast Nat.sqrt_le' n.log2) hl
      (sq_nonneg _) (by positivity)).trans (dyadic (by omega : 0 < n))
  refine ⟨h2, ?_⟩
  unfold slack root
  push_cast
  rw [log_pow]
  push_cast
  linarith

/-- Absorb a fixed step multiplier, the shift n+1 and the entire slack
factor. The exponent a/d is unchanged. -/
private theorem convertClock (a d b c : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), 2 ≤ n → 0 ≤ t →
      t^d ≤ ((n:ℝ)+1)^a * (slack n:ℝ)^b → (c:ℝ)*t ≤ rate a d C n := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨c + ((a:ℝ) + 2*b) / d, by positivity, ?_⟩
  intro n t hn ht h
  rw [rate, ← exp_add]
  rcases ht.eq_or_lt with e | ht
  · rw [← e, mul_zero]
    exact exp_nonneg _
  obtain ⟨h2, hs⟩ := log_bounds hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hc : log ((c:ℝ)+1) ≤ c * √(log n) := by
    calc
      _ ≤ log ((2:ℝ)^c) := log_le_log (by positivity) (by exact_mod_cast
        (show c + 1 ≤ 2^c from Nat.lt_two_pow_self))
      _ = (c:ℝ) * log 2 := log_pow _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hnext : log ((n:ℝ)+1) ≤ log n + √(log n) := by
    calc
      _ ≤ log ((n:ℝ)*2) := log_le_log (by positivity) (by linarith)
      _ = log n + log 2 := log_mul (by positivity) (by norm_num)
      _ ≤ _ := add_le_add_right h2 _
  have hsl : 0 < (slack n:ℝ) := by exact_mod_cast slack_pos n
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at he
  have htime : log t ≤ a / (d:ℝ) * log n + ((a:ℝ)+2*b)/d * √(log n) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hd']
    linarith [mul_le_mul_of_nonneg_left hnext (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b)]
  refine le_trans (mul_le_mul_of_nonneg_right (show (c:ℝ) ≤ c+1 by simp) ht.le) ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
    log_mul (by positivity) ht.ne']
  linarith

theorem square (b c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), 2 ≤ n → 0 ≤ t →
      t^2 ≤ ((n:ℝ)+1)^3 * (slack n:ℝ)^b → (c:ℝ)*t ≤ rate 3 2 C n :=
  convertClock 3 2 b c (by decide)

theorem cube (b c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), 2 ≤ n → 0 ≤ t →
      t^3 ≤ ((n:ℝ)+1)^5 * (slack n:ℝ)^b → (c:ℝ)*t ≤ rate 5 3 C n :=
  convertClock 5 3 b c (by decide)

end RealT4.Rates

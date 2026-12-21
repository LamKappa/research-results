import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A common integral grid of rates. One unit is 1/16000000 of log₂ X.
The scale is chosen by an integer ceiling logarithm. -/
namespace Word3.Scale

abbrev precision : ℕ := 16000000
abbrev reserve : ℕ := 15999999
abbrev gamma : ℕ := 5395200
abbrev S : ℕ := 2763200
abbrev Head : ℕ := 6064000
abbrev End : ℕ := 1777600
abbrev H : ℕ := 10604800
abbrev Tag : ℕ := 983200
abbrev Rest : ℕ := 3580000
abbrev D : ℕ := 4563200
abbrev Y : ℕ := 6227200

def number (u n : ℕ) := Nat.clog (u^reserve) n
variable {n u z : ℕ}

structure Fits (u n z : ℕ) : Prop where
  positive : 1 < z
  large : z^(reserve-1) ≤ n
  enough : n ≤ z^reserve
  round : z^reserve ≤ u^reserve * n

theorem fit (hu : 1 < u) (hn : 1 < n) (hlarge : (u^reserve)^reserve ≤ n) :
    Fits u n (u^number u n) := by
  have hb : 1 < u^reserve := Nat.one_lt_pow (by decide) hu
  have hv : 0 < number u n := Nat.clog_pos hb hn
  have h₁ := Nat.one_lt_pow hv.ne' hu
  have h₂ : n ≤ (u^number u n)^reserve := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.le_pow_clog hb n
  have h₃ : (u^number u n)^reserve ≤ u^reserve*n := by
    have ht : (u^reserve)^((number u n).pred) < n := Nat.pow_pred_clog_lt_self hb hn
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    have he : (u^reserve)^(number u n) = u^reserve * (u^reserve)^(number u n).pred := by
      rw [← pow_succ',show (number u n).pred + 1 = number u n from Nat.succ_pred_eq_of_pos hv]
    exact he.trans_le (Nat.mul_le_mul_left _ ht.le)
  have h₄ : u^reserve ≤ u^number u n :=
    (Nat.pow_le_pow_iff_left (by decide : reserve ≠ 0)).mp (hlarge.trans h₂)
  refine ⟨h₁,?_,h₂,h₃⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt h₁)
  rw [← pow_succ',Nat.sub_add_cancel (by decide : 1 ≤ reserve)]
  exact h₃.trans (Nat.mul_le_mul_right n h₄)

theorem transfer {t C m j r : ℕ} (h : Fits u n z)
    (ht : t ≤ C * z^m) (rate : m*j ≤ reserve*r) :
    t^j ≤ (C^j * (u^reserve)^r) * (n+2)^r := by
  calc
    _ ≤ (C*z^m)^j := Nat.pow_le_pow_left ht _
    _ = C^j*z^(m*j) := by rw [mul_pow,pow_mul]
    _ ≤ C^j*z^(reserve*r) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := h.positive;omega) rate)
    _ ≤ C^j*(u^reserve*n)^r := by
      rw [pow_mul z reserve]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.round _)
    _ ≤ _ := by rw [mul_pow,←mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem to_time {t C : ℕ} (h : Fits u n z) (ht : t ≤ C * z^29370900) :
    t^10000 ≤ (C^10000 * (u^reserve)^18357) * (n+2)^18357 := transfer h ht (by decide)

theorem to_space {s C : ℕ} (h : Fits u n z) (ht : s ≤ C * z^26606700) :
    s^1000 ≤ (C^1000 * (u^reserve)^1663) * (n+2)^1663 := transfer h ht (by decide)

end Word3.Scale

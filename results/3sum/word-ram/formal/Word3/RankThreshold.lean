import Word3.Rank
import Mathlib.Data.Nat.Choose.Bounds

/-!
A sufficient all-large-n bound for the final score test.
The input assumptions concern only the chosen dimensions and the integer
scale. They make no reference to scores, the returned data, or running time.
-/

namespace Word3.Rank

def powerCut (r : ℕ) := 2*r + 1 + 4 * 2^r * (r+1).factorial

theorem small_power (r d : ℕ) (hd : powerCut r ≤ d) :
    4 * (d+1)^r ≤ 2^d := by
  unfold powerCut at hd
  let x := d + 1 - (r+1)
  have h₁ : d+1 ≤ 2*x := by unfold x; omega
  have h₂ : 4 * 2^r * (r+1).factorial ≤ x := by unfold x; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (r+1))
  calc
    _ ≤ (r+1).factorial * (4*(2*x)^r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
    _ = (4 * 2^r * (r+1).factorial) * x^r := by rw [mul_pow]; ring
    _ ≤ x * x^r := Nat.mul_le_mul_right _ h₂
    _ = x^(r+1) := (pow_succ' _ _).symm
    _ ≤ d.descFactorial (r+1) := Nat.pow_sub_le_descFactorial _ _
    _ = (r+1).factorial * d.choose (r+1) := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

def digitThreshold (κ k : ℕ) := (powerCut (2*k*κ) + 1)^(2*k)

theorem digit_power_le {b d κ k n : ℕ} (hb : 2 ≤ b) (hκ : 0 < κ)
    (hd : b^d ≤ 4*n^κ) (ht : digitThreshold κ k ≤ n) :
    (d+1)^(2*k) ≤ n := by
  by_cases h : powerCut (2*k*κ) ≤ d
  · have he := (small_power _ _ h).trans ((Nat.pow_le_pow_left hb d).trans hd)
    rw [pow_mul (d+1) (2*k) κ] at he
    exact (Nat.pow_le_pow_iff_left hκ.ne').mp
      (Nat.le_of_mul_le_mul_left he (by decide : 0 < 4))
  · exact (Nat.pow_le_pow_left (Nat.add_le_add_right (le_of_not_ge h) 1) _).trans ht

/-- Integer-only size conditions for the three parts of the projection.
q is a reciprocal slack parameter, X the common scale. -/
structure Dimensions (p n h l t X q : ℕ) : Prop where
  primeSize : 512 ≤ p
  prefixSize : p^(h+l) ≤ n
  tail : p^t ≤ n^2
  capacity : X^2 ≤ p^(2*h+l+t)
  scaleReserve : n^(q+1) ≤ X^q
  positive : 0 < q

namespace Dimensions

variable {p n h l t X q k : ℕ}

theorem growth (hd : Dimensions p n h l t X q) :
    8^(h+(l+t)) ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
  calc
    _ = (8^3)^(h+(l+t)) := by rw [← pow_mul,← pow_mul, Nat.mul_comm _ 3]
    _ ≤ p^(h+(l+t)) := Nat.pow_le_pow_left hd.primeSize _
    _ = p^(h+l) * p^t := by rw [← Nat.add_assoc, pow_add p (h+l)]
    _ ≤ n * n^2 := Nat.mul_le_mul hd.prefixSize hd.tail
    _ = _ := by ring

theorem high_size (hd : Dimensions p n h l t X q) :
    p^h ≤ n := by
  have hp := hd.primeSize
  exact (Nat.pow_le_pow_right (show 0 < p by omega) (Nat.le_add_right _ _)).trans hd.prefixSize

theorem lower (hd : Dimensions p n h l t X q) (hn : 1 < n) (hk : 3*q ≤ k) :
    n^(2*k+6) ≤ p^(2*h*k+(l+t)*k) := by
  apply (Nat.pow_le_pow_iff_left hd.positive.ne').mp
  calc
    _ = n^((2*k+6)*q) := (pow_mul _ _ _).symm
    _ ≤ n^((q+1)*(2*k)) := by
      apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn)
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2*k) q]
      omega
    _ = (n^(q+1))^(2*k) := pow_mul _ _ _
    _ ≤ (X^q)^(2*k) := Nat.pow_le_pow_left hd.scaleReserve _
    _ = (X^2)^(k*q) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ (p^(2*h+l+t))^(k*q) := Nat.pow_le_pow_left hd.capacity _
    _ = _ := by rw [← pow_mul,← pow_mul]; congr 1; ring

theorem threshold (hd : Dimensions p n h l t X q) {κ b d : ℕ} (hn : 1 < n)
    (hk : 3*q ≤ k) (hκ : 0 < κ) (hb : 2 ≤ b) (hdig : b^d ≤ 4*n^κ)
    (hlarge : digitThreshold κ k ≤ n) :
    Threshold p d k h l t n := by
  have hbin : (d+1).choose (2*k) ≤ n :=
    (Nat.choose_le_pow _ _).trans (digit_power_le hb hκ hdig hlarge)
  unfold Threshold initialC
  calc
    _ ≤ n * n * (n^(2*k+1) * n) :=
      Nat.mul_le_mul (Nat.mul_le_mul hd.growth hd.high_size) (Nat.mul_le_mul_left _ hbin)
    _ = n^(2*k+4) := by rw [pow_add n (2*k) 1,pow_add n (2*k) 4]; ring
    _ < n^(2*k+6) := (Nat.pow_lt_pow_iff_right hn).mpr (by omega)
    _ ≤ _ := hd.lower hn hk

end Dimensions
end Word3.Rank

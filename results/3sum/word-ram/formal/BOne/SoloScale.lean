import BOne.UniformCeiling
import BOne.PaintJobs

/-! A uniform coefficient for every polylogarithmic overhead,
including those measured at the enlarged control size. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}

namespace Budget
variable {n : ℕ}

def fee (K e : ℕ) := (Rank.powerCut e+1)^e * (unit+K+1)^e

theorem extended (n K : ℕ) : n+K+2 ≤ size n ^ (unit+K) := by
  have hk : K+1 ≤ size n ^ K := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (two n) K)
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul (lower n) hk)
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem digits (n K : ℕ) : bits (n+K) ≤ ((size n).log2+1)*(unit+K+1) := by
  have hz : 2 ≤ size n := two n
  have h : size n < 2^((size n).log2+1) :=
    (Nat.log2_lt (by omega : size n ≠ 0)).mp (Nat.lt_succ_self _)
  have t := (extended n K).trans_lt
    (Nat.pow_lt_pow_left h (show unit+K ≠ 0 by unfold unit;omega))
  rw [←pow_mul,←Nat.log2_lt (by omega : n+K+2 ≠ 0)] at t
  unfold bits
  rw [Nat.mul_succ]
  omega

theorem logs {z : ℕ} (hz : 2 ≤ z) (e : ℕ) :
    (z.log2+1)^e ≤ (Rank.powerCut e+1)^e*z := by
  by_cases he : Rank.powerCut e ≤ z.log2
  · have a := (Rank.small_power _ _ he).trans ((Nat.le_log2 (by omega : z ≠ 0)).mp le_rfl)
    have b : z ≤ (Rank.powerCut e+1)^e*z :=
      Nat.le_mul_of_pos_left z (Nat.pow_pos (Nat.succ_pos _))
    omega
  exact (Nat.pow_le_pow_left (by omega : z.log2+1 ≤ Rank.powerCut e+1) e).trans
    (Nat.le_mul_of_pos_right _ (by omega))

theorem allowance (n K e : ℕ) :
    bits (n+K)^e ≤ fee K e * size n := by
  apply (Nat.pow_le_pow_left (digits n K) e).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ (logs (two n) e)).trans_eq (mul_right_comm _ _ _)

theorem narrow (n : ℕ) : width n ≤ fee 0 1*size n := by
  have e := allowance n 0 1
  rw [pow_one,Nat.add_zero] at e
  exact (Nat.le_succ _).trans e

theorem active (n : ℕ) : n+4 ≤ size n ^ space := padded (by decide)

theorem charged (n K e c : ℕ) :
    charge (n+K) (c * size n ^ time) e ≤ (c+1)*fee K e * size n^(time+1) := by
  have z : 0 < size n ^ time := Nat.pow_pos (Nat.zero_lt_of_lt (two n))
  have le : c * size n ^ time + 1 ≤ (c+1)*size n^time := by rw [Nat.succ_mul];omega
  apply (Nat.mul_le_mul le (allowance n K e)).trans_eq
  rw [pow_succ (size n) time];ac_rfl

theorem normalize {a c u r i : ℕ} (h : a ≤ c * size n ^ u)
    (bound : u*r ≤ unit*i) :
    a^r ≤ c^r*(2^unit*4)^i*(n+2)^i := by
  apply (Nat.pow_le_pow_left h r).trans
  rw [mul_pow,←pow_mul]
  have t := Nat.pow_le_pow_right (Nat.zero_lt_of_lt (two n)) bound
  have l : size n ^ unit ≤ (2^unit*4)*(n+2) :=
    (upper n).trans_eq (by rw [Nat.mul_assoc];congr 1;omega)
  rw [pow_mul _ unit i] at t
  apply (Nat.mul_le_mul_left (c^r) (t.trans (Nat.pow_le_pow_left l i))).trans_eq
  rw [mul_pow,Nat.mul_assoc]

end Budget
end BOne.Single

import BOne.Quotient

/-! Simultaneous numerical bounds for a dense pass.
Here l counts shapes, N counts queries, v is the product of suffix
width by frequency count, and a is the number of rank prefixes. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace BOne.Layer
open Seven BOne.Arrays
variable {z l N v a : ℕ}

theorem prices (hz : 100 ≤ z) (hl : l ≤ z) (hn : N ≤ z^memBits)
    (hv : v ≤ z^(memBits+1)) (ha : a*v ≤ z^(timeBits+1)) (hq : a*N ≤ z^timeBits) :
    N+(N+(N+(N+(3*N+13*v)+1))) ≤ z^(memBits+2) ∧
    l*(l+1+(a*(N+v)+N))+N ≤ z^(timeBits+3) := by
  have h₀ : 0 < z := by omega
  have hm : N ≤ z^(memBits+1) := hn.trans (Nat.pow_le_pow_right h₀ (Nat.le_succ _))
  have ht : N ≤ z^(timeBits+1) :=
    hm.trans (Nat.pow_le_pow_right h₀ (by decide : memBits+1 ≤ timeBits+1))
  have hy : z ≤ z^(timeBits+1) := Nat.le_self_pow (Nat.succ_ne_zero _) z
  have hw : a*N ≤ z^(timeBits+1) := hq.trans (Nat.pow_le_pow_right h₀ (Nat.le_succ _))
  constructor
  · have hx : 0 < z^(memBits+1) := Nat.pow_pos h₀
    apply le_trans _ ((Nat.mul_le_mul_right (z^(memBits+1)) hz).trans_eq (pow_succ' ..).symm)
    omega
  · have b : l+1+(a*(N+v)+N) ≤ 5*z^(timeBits+1) := by rw [Nat.mul_add a];omega
    have c := Nat.mul_le_mul hl b
    rw [Nat.mul_left_comm z 5,←pow_succ', show timeBits+1+1 = timeBits+2 from rfl] at c
    have d : N ≤ z^(timeBits+2) := ht.trans (Nat.pow_le_pow_right h₀ (Nat.le_succ _))
    apply le_trans _ ((Nat.mul_le_mul_right (z^(timeBits+2)) hz).trans_eq (pow_succ' ..).symm)
    omega

variable {X F : Type} [Fintype F] {r J : ℕ} {s c u t : X → ℕ}

theorem measured (x : X) (hz : 100 ≤ z) (hl : (J+1)^s x ≤ z)
    (hn : t x ≤ z^memBits) (hv : Prefix.volume F r c s x ≤ z^(memBits+1))
    (ha : r^u x*Prefix.volume F r c s x ≤ z^(timeBits+1))
    (hq : r^u x*t x ≤ z^timeBits) :
    t x + denseSpace F r c s t x ≤ z^(memBits+2) ∧
    denseTime F J r u c s t x + t x ≤ z^(timeBits+3) :=
  prices hz hl hn hv ha hq

end BOne.Layer

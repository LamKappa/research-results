import Word3.OrbitMask

/-! Kernel-checked integer identities for one four-bit group and for one
integral unit of the rate parameters. No floating-point logarithms. -/
set_option autoImplicit false
namespace Word3.Orbit
open Finset

def lowTilt : Mask → ℕ := bySize 446 667 1000
def highTilt : Mask → ℕ := bySize 4 3 2

def numerator1 : ℕ := 31853*4*5*446 + 1568*6*3*667 + 13953*7*1000
def numerator2 : ℕ := 31853*4*6*446 + 1568*26*667 + 13953*4*3*1000
def numerator3 : ℕ := 31853*4*7*446 + 1568*6*6*667 + 13953*4*5*1000
def numerator : Mask → ℕ := bySize numerator1 numerator2 numerator3

def low8 (a b : Mask) (r : Slot) : ℕ := 8 / 2 ^ cross a b r

theorem low8_eq (a b : Mask) (r : Slot) : low8 a b r * 2 ^ cross a b r = 8 := by
  unfold low8
  exact Nat.div_mul_cancel (pow_dvd_pow 2 (cross_le a b r) : 2 ^ cross a b r ∣ 2 ^ 3)

theorem same_low (a : Mask) : (∑ r : Slot, low8 a a r) = 20 := by
  revert a
  decide +kernel

theorem same_high (a : Mask) : (∑ r : Slot, 2 ^ cross a a r) ≤ 10 := by
  revert a
  decide +kernel

theorem lowTilt_pos (a : Mask) : 0 < lowTilt a := by revert a; decide +kernel
theorem highTilt_pos (a : Mask) : 0 < highTilt a := by revert a; decide +kernel

set_option maxHeartbeats 2000000 in
theorem different_low (a : Mask) (r : Slot) :
    (∑ b : Mask, perMask b * low8 a b r * lowTilt b) = numerator a := by
  revert a r
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem different_high (a : Mask) (r : Slot) :
    2 * (∑ b : Mask, perMask b * 2 ^ cross a b r * highTilt b) ≤ 5 * 192632 * highTilt a := by
  revert a r
  decide +kernel

def fixed (w : Slot → Bool) (r : Slot) : Prop := ∀ i, w (r+i) = w i
instance decFixed (w : Slot → Bool) (r : Slot) : Decidable (fixed w r) := by
  unfold fixed
  infer_instance

theorem fixed_sum :
    (∑ r : Slot, (univ.filter (fun w : Slot → Bool => fixed w r)).card) = 28 := by
  decide +kernel

/-- Reciprocal saving on same labels after a non-zero shift. -/
theorem same_bound_nat : 5 ^ 48158 * 2 ^ 32640 ≤ (8:ℕ) ^ 48158 := by decide +kernel

/-- The tilted product for distinct labels saves at least qM bits. -/
theorem different_bound_nat :
    numerator1^127412 * numerator2^9408 * numerator3^55812 * 2^169888 ≤
      (8*192632*446)^127412 * (8*192632*667)^9408 * (8*192632*1000)^55812 := by
  decide +kernel

/-- The forward rate is no larger than 0.331 per physical bit. -/
theorem high_bound_nat : 5^250 ≤ (2:ℕ)^(250+331) := by decide +kernel

/-- The expected nonfree fraction fits inside one quarter of the guaranteed
occupied fraction. -/
theorem free_bound_nat : 15360000 * 2^130560 * 7^192632 ≤ (16:ℕ)^192632 := by decide +kernel

end Word3.Orbit

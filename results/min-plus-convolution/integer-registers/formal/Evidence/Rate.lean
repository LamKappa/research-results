import MinPlus.Machine

/-! Exact natural-number versions of the rates. -/
namespace MinPlus.Rate
open RealT4 Wire
noncomputable section

def exponent (l : ℕ) := (l+2).log2.sqrt
def threeHalves (l cost factor : ℕ) : Prop :=
  cost^2 ≤ (l+1)^3 * factor^2

theorem npositive (l : ℕ) : l+1 ≤ volume l :=
  (sizes l).1.trans_le (Nat.le_mul_of_pos_right _ (show 0 < side l by unfold side; positivity))

theorem nlog (l : ℕ) : (4*volume l).log2 ≤ 8*(l+2).log2 := by
  have he : 4*volume l = 2^(2+3*depth l) := by
    unfold volume pad side
    rw [pow_add, Nat.mul_comm 3, pow_mul]; ring
  have hx := bits_mono (show l ≤ l+2 by omega)
  have hy := bits_mono (show 2 ≤ l+2 by omega)
  rw [show bits 2 = 2 by decide] at hy
  rw [he,Nat.log2_two_pow]
  unfold depth
  unfold bits at *
  omega

theorem root_bound (l : ℕ) : root (4*volume l) ≤ 6*exponent l := by
  have hlo : 1 ≤ exponent l := by
    have hz := bits_mono (show 2 ≤ l+2 by omega)
    rw [show bits 2 = 2 by decide] at hz
    unfold bits at hz
    exact Nat.sqrt_le_sqrt (show 1 ≤ (l+2).log2 by omega)
  have hx : (l+2).log2 < (exponent l+1)^2 := by
    rw [pow_two]; exact Nat.lt_succ_sqrt _
  have hlt : (4*volume l).log2 < (6*exponent l)^2 := by
    have ha : exponent l+1 ≤ 2*exponent l := by omega
    have hb := Nat.pow_le_pow_left ha 2
    nlinarith only [nlog l,hx,hb,sq_nonneg (exponent l)]
  unfold root
  exact (Nat.sqrt_lt).mpr (by simpa [pow_two] using hlt)

theorem overhead (l : ℕ) : slack (4*volume l)^5 ≤ 2^(30*exponent l) := by
  unfold slack
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := root_bound l; omega)

theorem transfer {l t h : ℕ} (e : t ≤ volume l * h) :
    threeHalves l t (8*h) := by
  unfold threeHalves
  calc
    _ ≤ (volume l * h)^2 := Nat.pow_le_pow_left e 2
    _ ≤ 64*(l+1)^3 * h^2 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (volume_sq l)
    _ = _ := by ring

theorem transferA {l t h : ℕ} (e : t ≤ volume l * slack (4*volume l)^5 * h) :
    threeHalves l t (8*2^(30*exponent l)*h) := by
  rw [Nat.mul_assoc 8]
  apply transfer
  rw [← Nat.mul_assoc]
  exact e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (overhead l)))

end
end MinPlus.Rate

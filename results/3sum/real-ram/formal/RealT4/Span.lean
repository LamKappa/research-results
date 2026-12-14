import RealT4.Sphere

namespace RealT4

/-- One more than the integer square root of the binary order. -/
def root (r : ℕ) := r.log2.sqrt+1
def slack (r : ℕ) := 2^root r
theorem root_pos (r : ℕ) : 0 < root r := Nat.succ_pos _
theorem root_mono {r q : ℕ} (h : r ≤ q) : root r ≤ root q := by
  apply Nat.succ_le_succ
  exact Nat.sqrt_le_sqrt (Nat.le_of_succ_le_succ (bits_mono h))
theorem slack_mono {r q : ℕ} (h : r ≤ q) : slack r ≤ slack q :=
  Nat.pow_le_pow_right (by decide) (root_mono h)
theorem slack_pos (r : ℕ) : 0 < slack r := by unfold slack; positivity
theorem root_lt_slack (r : ℕ) : root r < slack r := Nat.lt_two_pow_self

namespace Sphere
def height (r : ℕ) := r.log2 / root r + 1
def row (r : ℕ) (i : Fin r) := code (slack r) (height r) i.val
def width (r : ℕ) := span (slack r) (height r)

theorem height_le (r : ℕ) : height r ≤ root r :=
  (Nat.div_lt_iff_lt_mul (root_pos r)).mpr (Nat.lt_succ_sqrt r.log2)

theorem capacity (r : ℕ) : r < slack r ^ height r := by
  unfold slack height
  rw [← Nat.pow_mul]
  apply lt_of_lt_of_le (fits_bits r)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_succ]
  have := Nat.div_add_mod r.log2 (root r)
  have := Nat.mod_lt r.log2 (root_pos r)
  unfold bits
  omega

theorem capacity_upper {r : ℕ} (hr : 0 < r) : slack r ^ height r ≤ r * slack r := by
  unfold slack height
  rw [← Nat.pow_mul, Nat.mul_succ, Nat.pow_add]
  apply Nat.mul_le_mul_right
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans
    (Nat.log2_self_le hr.ne')

theorem width_bound {r : ℕ} (hr : 0 < r) : width r ≤ r * slack r ^ 5 := by
  let R := slack r
  have h₀ : height r + 1 ≤ R := lt_of_le_of_lt (height_le r) (root_lt_slack r)
  have h₁ : height r * R^2 + 1 ≤ R*R^2 := by
    have he := Nat.mul_le_mul_right (R^2) h₀
    rw [Nat.succ_mul] at he
    have hp : 0 < R^2 := Nat.pow_pos (slack_pos r)
    omega
  have h₂ : 2^height r ≤ R := Nat.pow_le_pow_right (by decide) (height_le r)
  unfold width span
  rw [mul_pow]
  exact (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ (capacity_upper hr))).trans
    (le_of_eq (by change R*R^2*(R*(r*R)) = r*R^5; ring))

theorem row_lt {r : ℕ} (i : Fin r) : row r i < width r :=
  small_code (slack_pos r) _ _

theorem row_free (r : ℕ) : NoMid (row r) := by
  intro i j t eq
  have h := strict_mid (slack_pos r) (i.isLt.trans (capacity r)) (j.isLt.trans (capacity r))
    (t.isLt.trans (capacity r)) eq
  exact ⟨Fin.ext h.1, Fin.ext h.2⟩

theorem row_injective (r : ℕ) : Function.Injective (row r) := by
  intro i j he
  exact (row_free r i j j (by rw [he, two_mul])).1

theorem group_span {r q D K : ℕ} (hr : 0 < r) (hrq : r ≤ q) (hd : r*D ≤ 2*q) :
    2*width r*D*K ≤ 4*q*K*slack q^5 := by
  have hw := (width_bound hr).trans
    (Nat.mul_le_mul_left r (Nat.pow_le_pow_left (slack_mono hrq) 5))
  calc
    _ ≤ 2*(r*slack q^5)*D*K := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 hw))
    _ = 2*(r*D)*K*slack q^5 := by ring
    _ ≤ 2*(2*q)*K*slack q^5 := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 hd))
    _ = _ := by ring

end Sphere
end RealT4

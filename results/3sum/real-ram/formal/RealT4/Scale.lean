import RealT4.RandomProgram

namespace RealT4.Scale
open RealT4.Circuit

/-- Powers of two make the two balancing identities exact. -/
def scale (n : ℕ) := n.log2 / 6 + 1
def height (k : ℕ) := 6*k+1
def size (k : ℕ) := 2^(6*k)
def rad (k : ℕ) := 2^(3*k)
def cub (k : ℕ) := 2^(2*k)
def sides (k : ℕ) := 2^(4*k)
def rateR (k : ℕ) := 2^(9*k)
def rateD (k : ℕ) := 2^(10*k)

theorem height_pos (k : ℕ) : 0 < height k := Nat.succ_pos _
theorem size_pos (k : ℕ) : 0 < size k := Nat.pow_pos (by decide)
theorem rad_pos (k : ℕ) : 0 < rad k := Nat.pow_pos (by decide)
theorem cub_pos (k : ℕ) : 0 < cub k := Nat.pow_pos (by decide)
theorem sides_pos (k : ℕ) : 0 < sides k := Nat.pow_pos (by decide)

theorem scale_pos (n : ℕ) : 0 < scale n := Nat.succ_pos _
theorem scale_le (n : ℕ) : 6*scale n ≤ n.log2+6 := by unfold scale;omega
theorem size_fit (n : ℕ) : n < size (scale n) := by
  apply Nat.lt_of_lt_of_le (fits_bits n)
  exact Nat.pow_le_pow_right (by decide) (by unfold bits scale; omega)
theorem size_le (n : ℕ) : size (scale n) ≤ 64*(n+1) := by
  have hn : 2^n.log2 ≤ n+1 := by
    by_cases he : n=0
    · subst n;decide
    · exact (Nat.log2_self_le he).trans (Nat.le_succ _)
  apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (scale_le n))
  rw [pow_add,mul_comm _ (2^6)]
  exact Nat.mul_le_mul_left 64 hn

theorem size_small (k : ℕ) : size k < 2^height k :=
  Nat.pow_lt_pow_right (by decide) (by unfold height;omega)

theorem rad_square (k : ℕ) : rad k*rad k=size k := by
  unfold rad size;rw [← pow_add];congr 1;omega
theorem cub_side (k : ℕ) : cub k*cub k=sides k := by
  unfold cub sides;rw [← pow_add];congr 1;omega
theorem cub_product (k : ℕ) : sides k*cub k=size k := by
  unfold cub sides size;rw [←pow_add];congr 1;omega
theorem rate_r (k : ℕ) : size k*rad k=rateR k := by
  unfold size rad rateR;rw [←pow_add];congr 1;omega
theorem rate_d (k : ℕ) : size k*sides k=rateD k := by
  unfold size sides rateD;rw [←pow_add];congr 1;omega
theorem rate_d2 (k : ℕ) : sides k*cub k*(cub k*cub k)=rateD k := by
  rw [cub_product,cub_side,rate_d]
theorem r_power (k : ℕ) : rateR k ^ 2 = size k ^ 3 := by
  unfold rateR size;rw [← pow_mul,← pow_mul];congr 1;omega
theorem d_power (k : ℕ) : rateD k ^ 3 = size k ^ 5 := by
  unfold rateD size;rw [← pow_mul,← pow_mul];congr 1;omega

theorem rad_le (k : ℕ) : rad k ≤ size k := Nat.pow_le_pow_right (by decide) (by omega)
theorem sides_le (k : ℕ) : sides k ≤ size k := Nat.pow_le_pow_right (by decide) (by omega)
theorem size_r (k : ℕ) : size k ≤ rateR k := Nat.pow_le_pow_right (by decide) (by omega)
theorem size_d (k : ℕ) : size k ≤ rateD k := Nat.pow_le_pow_right (by decide) (by omega)
theorem size_short (k : ℕ) : size k ≤ words (height k) 1 :=
  Nat.pow_le_pow_right (by decide) (by unfold height;omega)
theorem rateR_short (k : ℕ) : rateR k ≤ words (height k) 2 :=
  Nat.pow_le_pow_right (by decide) (by unfold height;omega)
theorem rateD_short (k : ℕ) : rateD k ≤ words (height k) 2 :=
  Nat.pow_le_pow_right (by decide) (by unfold height;omega)

theorem height_short (n : ℕ) : height (scale n) ≤ bits n+6 := by
  unfold height bits; have := scale_le n;omega
theorem scale_root (n : ℕ) : rootLen (height (scale n)) ≤ 5 * root n := by
  have he : n.log2 < root n*root n := Nat.lt_succ_sqrt n.log2
  have hp : 1 ≤ root n := root_pos _
  have hh := height_short n
  unfold bits at hh
  have hs := Nat.sqrt_le (height (scale n))
  have hm : (height (scale n)).sqrt < 5*root n := by
    by_contra hl
    have h0 := le_of_not_gt hl
    nlinarith [Nat.mul_le_mul h0 h0]
  exact hm

theorem slow_bound (n k : ℕ) : slow (height (scale n)) k ≤ slack n ^ (5*k) := by
  unfold slow slack
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_right k (scale_root n)
  nlinarith

end RealT4.Scale

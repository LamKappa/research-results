import RP.Exchange.Counting

/-! A bound with an integer safety factor. For groups of size d on d rails
of b arms, Y is the cut-off on the number of groups selected. -/
namespace Exchange
open Finset
def base (d : ℕ) := 2 * ((8*d)*(2*d))^d
def scale (d m : ℕ) := 2*d + (base d)^(4*m)

theorem two_le_scale {d m : ℕ} : 2*d ≤ scale d m := Nat.le_add_right _ _
theorem scale_pos {d m : ℕ} (hd : 0 < d) : 0 < scale d m := by
  exact (show 0 < 2*d by omega).trans_le two_le_scale

theorem safety {d m b k h : ℕ} (hd : 0 < d)
    (hsmall : scale d m * k ≤ b) (hh : k ≤ 4*m*h) :
    (base d)^k * k^h ≤ b^h := by
  have hp : 0 < base d := by unfold base;positivity
  calc
    _ ≤ (base d)^(4*m*h) * k^h :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp hh)
    _ = ((base d)^(4*m)*k)^h := by rw [pow_mul,mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left
      ((Nat.mul_le_mul_right k (Nat.le_add_left _ (2*d))).trans hsmall) h

theorem numerical_bound {d m b k t h : ℕ} (hd : 0 < d) (hk : 0 < k)
    (ht : k ≤ t) (hn : k+t+h = d*k) (hs : k ≤ 4*m*h)
    (hc : scale d m * k ≤ b) :
    2^k * (2*d*b).choose k * (d*b).choose t * (2*(d*k))^(d*k) ≤ b^(d*k) := by
  have ha : (2*d*b).choose k * k^k ≤ (8*d*b)^k := by
    convert subsets_le (2*d*b) k using 2; ring
  have hb : (d*b).choose t * k^t ≤ (8*d*b)^t := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht t)).trans ((subsets_le _ _).trans ?_)
    apply Nat.pow_le_pow_left
    rw [show 4 * (d*b) = 4*d*b by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hx : (8*d)^(k+t) ≤ (8*d)^(d*k) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hy := safety hd hc hs
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k^(k+t) by positivity)
  calc
    _ = 2^k * (((2*d*b).choose k * k^k) * ((d*b).choose t * k^t)) *
        (2*(d*k))^(d*k) := by rw [pow_add];ring
    _ ≤ 2^k * ((8*d*b)^k * (8*d*b)^t) * (2*(d*k))^(d*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb))
    _ = 2^k * ((8*d)^(k+t) * b^(k+t)) * (2*(d*k))^(d*k) := by
      rw [← pow_add, mul_pow (8*d)]
    _ ≤ 2^k * ((8*d)^(d*k) * b^(k+t)) * (2*(d*k))^(d*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx))
    _ = ((base d)^k * k^h) * b^(k+t) * k^(k+t) := by
      unfold base
      rw [mul_pow 2 _ k, ← pow_mul, mul_pow ((8*d)) (2*d),
        ← Nat.mul_assoc 2 d k, mul_pow (2*d) k (d*k), ← hn, pow_add k (k+t) h]
      ring
    _ ≤ b^h * b^(k+t) * k^(k+t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy)
    _ = _ := by rw [mul_comm (b^h),← pow_add, hn]

def excess (m k : ℕ) := k/(4*m)+1
def target (d m k : ℕ) := d*k-k-excess m k

theorem small_indices {d m b k : ℕ} (hd : 4 ≤ d) (hm : 0 < m)
    (hk : 0 < k) (hc : scale d m * k ≤ b) :
    k ≤ target d m k ∧ k + target d m k + excess m k = d*k ∧ k ≤ 4*m*excess m k ∧
    2*k ≤ b ∧ target d m k ≤ d*b := by
  have ha := Nat.mul_le_mul_right k hd
  have hb : 2*k ≤ b := (Nat.mul_le_mul_right k
    (le_trans (by omega) (two_le_scale (d:=d) (m:=m)))).trans hc
  have hdb := Nat.mul_le_mul_left d (show k ≤ b by omega)
  have he : excess m k ≤ 2*k := by unfold excess;have := Nat.div_le_self k (4*m);omega
  have hc' : k ≤ 4*m*excess m k := by
    unfold excess
    rw [Nat.mul_add,Nat.mul_one]
    have hh := Nat.mod_lt k (show 0 < 4*m by omega)
    have := Nat.mod_add_div k (4*m)
    omega
  unfold target
  omega

end Exchange

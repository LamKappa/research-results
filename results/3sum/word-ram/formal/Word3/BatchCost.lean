import Word3.AllReads

/-! The number of cosets is largest on the shortest tails. The cost
accounts for their joint variation and includes level zero. -/
set_option autoImplicit false
noncomputable section
namespace Word3.Budget
open Probe Probe.Axes Wiring

variable {p m a κ k v e z n : ℕ}

theorem norm {u z i j : ℕ} (h : u ≤ z^i) (e : i = j) : u ≤ z^j := e ▸ h

def cosets (p m a e : ℕ) := 2^(bitsPer p m a - (selected p m a e).val)
def copies (p m a batches : ℕ) := p^directRows p m a * (2^directRows p m a * batches^a)
def groups (p m a batches e : ℕ) := copies p m a batches * cosets p m a e

theorem discounted {ℓ y t : ℕ} (hy : y ≤ t) (ht : 0 < t) :
    2^(ℓ - (Rank.chosenLevel ℓ y t).val) * y ≤ 2*t := by
  let j := (Rank.chosenLevel ℓ y t).val
  have hj : j ≤ ℓ := Nat.le_of_lt_succ (Rank.chosenLevel ℓ y t).isLt
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n:=j))
  rw [←mul_assoc,←pow_add,show j+(ℓ-j) = ℓ by omega,mul_comm _ y]
  exact (Rank.chosen_scale ℓ y t hy ht).le.trans_eq (by unfold j;ring)

theorem joint (h : Grid p m a z) (he : e ≤ tailRows p m a) :
    cosets p m a e * Transform.width p ^ e ≤ z^6227203 := by
  have hp : 0 < p := by have := h.pbig;omega
  have u : cosets p m a e * p^e ≤ 2*p^tailRows p m a :=
    discounted (Nat.pow_le_pow_right hp he) (Nat.pow_pos hp)
  have w : Transform.width p ≤ 2*p := by unfold Transform.width;omega
  have he' : 2^e ≤ z := by
    rw [h.root]
    exact Nat.pow_le_pow_right (by decide) (he.trans h.rows.2.2)
  apply (Nat.mul_le_mul_left (cosets p m a e) (Nat.pow_le_pow_left w e)).trans
  rw [mul_pow,mul_left_comm]
  exact norm (times (one he') (u.trans (times (one h.large) h.dimensions.2.2.2.2.2))) (by decide)

theorem coset_bound (h : Grid p m a z) : cosets p m a e ≤ z^2763201 :=
  (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans h.ell_pow

theorem origin_bound (h : Grid p m a z) : 2^directRows p m a ≤ z := by
  rw [h.root]
  exact Nat.pow_le_pow_right (by decide) h.rows.1

theorem copy_bound (h : Grid p m a z) {r : ℕ} (hr : r ≤ 2^m) :
    copies p m a r ≤ z^2763203 := by
  have tr : r^a ≤ z := by
    rw [h.root,pow_mul]
    exact Nat.pow_le_pow_left hr _
  exact norm (times h.direct_range.2 (times (one (origin_bound h)) (one tr))) (by decide)

theorem group_bound (h : Grid p m a z) {r : ℕ} (hr : r ≤ 2^m) :
    groups p m a r e ≤ z^5526404 :=
  norm (times (copy_bound h hr) (coset_bound h)) (by decide)

theorem frequency_bound (h : Grid p m a z) {r : ℕ} (hr : r ≤ 2^m)
    (he : e ≤ tailRows p m a) :
    groups p m a r e * Transform.width p ^ e ≤ z^8990406 := by
  rw [groups,mul_assoc]
  exact norm (times (copy_bound h hr) (joint h he)) (by decide)

theorem core_bound (cfg : Scale.Settings κ p m k) (h : Grid p m (k*v) (Scale.root m k v))
    {r : ℕ} (hr : r ≤ 2^m) (he : e ≤ tailRows p m (k*v)) :
    groups p m (k*v) r e * (Transform.width p ^ e * Rad p (25*m) k ^ v) ≤
      Scale.root m k v ^ 29369632 := by
  rw [←mul_assoc]
  exact norm (times (frequency_bound h hr he) (Scale.product_size cfg v)) (by decide)

theorem output_bound (h : Grid p m a z) {r : ℕ} (hr : r ≤ 2^m)
    (hn : n ≤ z^Scale.reserve) :
    (2^directRows p m a * r^a) * cosets p m a e * (n * p^highRows p m a) ≤ z^29368005 := by
  have tr : r^a ≤ z := by
    rw [h.root,pow_mul]
    exact Nat.pow_le_pow_left hr _
  exact norm (times (times (times (one (origin_bound h)) (one tr)) (coset_bound h))
    (times hn h.dimensions.2.1)) (by decide)

theorem space_bound (h : Grid p m a z) (hn : n ≤ z^Scale.reserve) :
    n * p^highRows p m a ≤ z^26604802 :=
  norm (times hn h.dimensions.2.1) (by decide)

end Word3.Budget

import Word3.ResolveCosts

/-! Explicit bounds for placing the two arenas. No larger input cutoff
is necessary for this part of the program. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

private theorem absorb {c z d e : ℕ} (h : c ≤ z) (he : d+1=e) : c*z^d ≤ z^e := by
  rw [←he,Nat.pow_succ']
  exact Nat.mul_le_mul_right _ h

private theorem bits_square {n z a : ℕ} (h : Scale.Fits a n z) (big : 100000000 ≤ z) :
    bits n ≤ 2*z^2 := by
  have lo := Nat.log2_le_self z
  have t : z.log2+1 ≤ 2*z := by omega
  have u : Scale.reserve+2 ≤ z := (by decide : Scale.reserve+2 ≤ 100000000).trans big
  apply h.digits.trans
  exact (Nat.mul_le_mul t u).trans_eq (by rw [Nat.pow_two,Nat.mul_assoc])

private theorem linear_space {n z a : ℕ} (h : Scale.Fits a n z) (big : 100000000 ≤ z) :
    words n ≤ z^16000002 := by
  have lo := h.enough
  have hp := Nat.one_le_pow Scale.reserve z (Nat.zero_lt_of_lt h.positive)
  have hi : n+1 ≤ 2*z^Scale.reserve := by omega
  have hd : charge n n 1 ≤ 4*z^(Scale.reserve+2) := by
    rw [charge,Nat.pow_one]
    apply (Nat.mul_le_mul hi (bits_square h big)).trans_eq
    rw [Nat.mul_mul_mul_comm,Nat.pow_add]
  apply (words_bits n).trans
  apply (Nat.mul_le_mul_left 32 hd).trans
  rw [←Nat.mul_assoc]
  exact absorb ((by decide : 32*4 ≤ 100000000).trans big)
    (by decide : Scale.reserve+2+1=16000002)

variable (u : Prepare.Data T w)

theorem work_small : words u.n ≤ u.z^16000002 := linear_space u.fitted u.grid.zbig

theorem archive_small (R : ℕ) : need u R ≤ R+u.z^16000001 :=
  (need_bound u R).trans (Nat.add_le_add_left
    (absorb ((by decide : 14 ≤ 100000000).trans u.grid.zbig)
      (by decide : 16000000+1=16000001)) _)

theorem elapsed_small : allowance u ≤ u.z^26790403 :=
  absorb ((by decide : 20 ≤ 100000000).trans u.grid.zbig)
    (by decide : 26790402+1=26790403)

theorem finish_small : finalTicks u ≤ u.z^16000001 :=
  (final_bound u).trans (absorb ((by decide : 12 ≤ 100000000).trans u.grid.zbig)
    (by decide : 16000000+1=16000001))

theorem subtotal_small : subtotal u ≤ u.z^26790404 :=
  (subtotal_bound u).trans (absorb ((by decide : 33 ≤ 100000000).trans u.grid.zbig)
    (by decide : 26790403+1=26790404))

end Word3.Resolve

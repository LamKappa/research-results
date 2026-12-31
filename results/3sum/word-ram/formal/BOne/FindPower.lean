import BOne.FindCosts

/- Adapted from Word3/ResolvePower.lean in W1 for the B1 integer design. -/

/-! Explicit bounds for placing the two arenas. No larger input cutoff
is necessary for this part of the program. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

private theorem absorb {c z d e : ℕ} (h : c ≤ z) (he : d+1=e) : c*z^d ≤ z^e := by
  rw [←he,Nat.pow_succ']
  exact Nat.mul_le_mul_right _ h

variable (u : BOne.Setup.Data T w)

theorem work_small : words u.n ≤ u.z^(Dims.reserve+1+1+1) := by
  have big : 100000000 ≤ u.z := u.zbig
  have h := u.fitted
  have he : bits u.n ≤ 6*u.z^2 := by
    have a := Nat.log2_le_self u.z
    have b : u.z.log2+1 ≤ 2*u.z := by omega
    have c : BOne.Dims.reserve+2 ≤ 3*u.z :=
      (by decide : BOne.Dims.reserve+2 ≤ 3*100000000).trans (Nat.mul_le_mul_left 3 big)
    apply h.digits_le.trans
    exact (Nat.mul_le_mul b c).trans_eq (by rw [Nat.mul_mul_mul_comm,Nat.pow_two])
  have lo : u.n ≤ u.z^BOne.Dims.reserve := u.fitted.enough
  have hp := Nat.one_le_pow BOne.Dims.reserve u.z u.positive
  have hi : u.n+1 ≤ 2*u.z^BOne.Dims.reserve := by omega
  have hd : charge u.n u.n 1 ≤ 12*u.z^(BOne.Dims.reserve+2) := by
    rw [charge,Nat.pow_one]
    apply (Nat.mul_le_mul hi he).trans_eq
    rw [Nat.mul_mul_mul_comm,Nat.pow_add]
  apply (words_bits u.n).trans
  apply (Nat.mul_le_mul_left 32 hd).trans
  rw [←Nat.mul_assoc]
  exact absorb ((by decide : 32*12 ≤ 100000000).trans big)
    (by decide : BOne.Dims.reserve+2+1=(Dims.reserve+1+1+1))

theorem archive_small (R : ℕ) : need u R ≤ R+u.z^(Dims.reserve+1+1) :=
  (need_bound u R).trans (Nat.add_le_add_left
    (absorb ((by decide : 14 ≤ 100000000).trans u.zbig)
      (by decide : (Dims.reserve+1)+1=(Dims.reserve+1+1))) _)

theorem elapsed_small : allowance u ≤ u.z^(elapsedBits+1) :=
  absorb ((by decide : 20 ≤ 100000000).trans u.zbig)
    (by decide : elapsedBits+1=(elapsedBits+1))

theorem finish_small : finalTicks u ≤ u.z^(Dims.reserve+1+1) :=
  (final_bound u).trans (absorb ((by decide : 12 ≤ 100000000).trans u.zbig)
    (by decide : (Dims.reserve+1)+1=(Dims.reserve+1+1)))

theorem subtotal_small : subtotal u ≤ u.z^(elapsedBits+1+1) :=
  (subtotal_bound u).trans (absorb ((by decide : 33 ≤ 100000000).trans u.zbig)
    (by decide : (elapsedBits+1)+1=(elapsedBits+1+1)))

end BOne.Resolve

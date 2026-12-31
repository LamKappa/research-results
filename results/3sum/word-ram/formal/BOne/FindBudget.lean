import BOne.FindPass

/-! Bound the actual two deletion lists, the high loop and the
low-label search. The low search runs per target, not per positive cell. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 660000
namespace BOne.Resolve
open Word3 Word3.Ram Word3.Grouped Word3.Resolve
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

abbrev elapsedBits := Seven.unit+2*Seven.siteBits

private theorem scale_le {z r s v : ℕ} (h : v ≤ z^r) (hz : 0 < z) (e : r ≤ s) :
    v ≤ z^s := h.trans (Nat.pow_le_pow_right hz e)

private theorem charge_rows {n c d a b z : ℕ} (hn : n ≤ z) (hc : c ≤ n)
    (hd : n*d ≤ z) (ha : n*a ≤ z) (hb : n*b ≤ z) :
    4*n+4*c*(d+(a+b)+1) ≤ 20*z := by
  have e := Nat.mul_le_mul_right (d+(a+b)+1) (Nat.mul_le_mul_left 4 hc)
  rw [Nat.mul_assoc 4 n, Nat.mul_add n,Nat.mul_add n,Nat.mul_add n,Nat.mul_one] at e
  omega

namespace View
variable (v : View T w)

theorem removed :
    v.n*(v.droppedA.length+v.droppedB.length) ≤ v.u.z^(Seven.memBits+4) := by
  have h := v.u.physical.input.collision_scans v.q
  have a := discarded_loss v.inst.A v.tags.left
  have b := discarded_loss v.inst.B v.tags.right
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add a b)).trans h

theorem elapsed_bound : v.elapsed ≤ 20*v.u.z^elapsedBits := by
  have h₁ : v.n ≤ v.u.z^elapsedBits :=
    scale_le v.u.fitted.enough v.u.positive (by decide : Seven.unit ≤ elapsedBits)
  have h₂ : v.n*p^v.h ≤ v.u.z^elapsedBits :=
    scale_le (v.u.turn v.q).cells v.u.positive (by decide : Seven.memBits ≤ elapsedBits)
  have h₃ : v.n*p^v.low ≤ v.u.z^elapsedBits := v.u.fitted.witness_work
  have h₄ := scale_le v.removed v.u.positive (by decide : Seven.memBits+4 ≤ elapsedBits)
  exact charge_rows h₁ v.u.ok.lengthC h₄ h₂ h₃

theorem charge_bound (j : ℕ) :
    charge v.n v.elapsed j ≤ (21*Dims.factor j)*v.u.z^(elapsedBits+1) :=
  v.u.fitted.charge (i:=elapsedBits) (A:=20) v.elapsed_bound j

end View
end BOne.Resolve

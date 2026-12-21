import Word3.ResolvePass

/-! Space and clock rates with the two deletion lists counted separately.
    The charged loop for low labels is per target, never per high cell. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace Word3.Resolve
open Ram Probe.Axes Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

private theorem mul_power {a b z r s : ℕ} (ha : a ≤ z^r) (hb : b ≤ z^s) :
    a*b ≤ z^(r+s) := (Nat.mul_le_mul ha hb).trans_eq (Nat.pow_add ..).symm

private theorem relax {a z r s : ℕ} (h : a ≤ z^r) (hz : 0 < z) (ht : r ≤ s) :
    a ≤ z^s := h.trans (Nat.pow_le_pow_right hz ht)

private theorem lower {z p h l t r s u e : ℕ} (a : z^r ≤ p^h) (b : z^s ≤ p^l)
    (c : z^u ≤ p^t) (he : r+(s+u)=e) : z^e ≤ p^(h+(l+t)) := by
  rw [←he,pow_add,pow_add z,pow_add p,pow_add p]
  exact Nat.mul_le_mul a (Nat.mul_le_mul b c)

private theorem cancel {a z r s t : ℕ} (hz : 0 < z) (h : a*z^s ≤ z^t) (ht : t=r+s) :
    a ≤ z^r := by
  rw [ht,pow_add] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hz)

private theorem multiply {a b z c r s t : ℕ} (ha : a ≤ z^r) (hb : b ≤ c*z^s) (he : r+s=t) :
    a*b ≤ c*z^t := by
  rw [←he,pow_add,Nat.mul_left_comm]
  exact Nat.mul_le_mul ha hb

private theorem four {a b c z t : ℕ} (h₁ : a ≤ z^t) (h₂ : b ≤ z^t) (h₃ : c ≤ z^t) (hp : 0 < z) :
    a+(b+c)+1 ≤ 4*z^t := by have := Nat.one_le_pow t z hp;omega

namespace View
variable (v : View T w)

theorem base_power : v.u.z^21395200 ≤ p^(v.h+v.low) := by
  obtain ⟨a,_,b,_,c,_⟩ := v.u.grid.dimensions
  exact lower a b c (by decide)

theorem eight : 8^(v.h+v.low) ≤ v.u.z^18 := by
  have hh : v.h + v.l ≤ 5*(m*v.u.copies) := v.u.grid.rows.2.1
  have ht : v.t ≤ m*v.u.copies := v.u.grid.rows.2.2
  have hz : v.u.z = 2^(m*v.u.copies) := v.u.grid.root
  rw [hz,show 8=2^3 by decide,←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold low
  omega

theorem collisions :
    (v.droppedA.length+v.droppedB.length)*p^(v.h+v.low) ≤
      8^(v.h+v.low)*(2*v.n^2) := by
  have h₀ := Scale.size_ok T.cfg v.u.large v.u.ok
  have hb : 0 < v.b := Nat.zero_lt_of_lt h₀.base
  have hp : v.b < p := by have := T.cfg.big;unfold b;omega
  have h := Rank.selected_collisions v.u.ok hb hp h₀.big (by decide : 0 < rankOrder)
    v.h v.l v.t (S:=reports T.block v.u.copies v.inst v.b v.off)
    (reports_valid _ _ _ _ _ (by have := T.cfg.psize;omega)) v.q
  have ha := discarded_loss v.inst.A v.tags.left
  have hb' := discarded_loss v.inst.B v.tags.right
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add ha hb')).trans h

theorem deleted : v.droppedA.length + v.droppedB.length ≤ v.u.z^10604817 := by
  have h := (Nat.mul_le_mul_left _ v.base_power).trans v.collisions
  have hn : v.n^2 ≤ v.u.z^(Scale.reserve*2) :=
    (Nat.pow_le_pow_left v.u.fitted.enough 2).trans_eq (Nat.pow_mul ..).symm
  have hu := mul_power v.eight (mul_power (a:=2) (r:=1) (by rw [Nat.pow_one];exact v.u.grid.large) hn)
  exact cancel v.u.grid.pos (h.trans hu) (by decide)

theorem low_size : p^v.low ≤ v.u.z^10790403 := by
  obtain ⟨_,_,_,hl,_,ht⟩ := v.u.grid.dimensions
  rw [low,Nat.pow_add]
  have e := mul_power hl ht
  rw [show Scale.D+2+(Scale.Y+1) = 10790403 by decide] at e
  exact e

theorem price_bound : v.price+1 ≤ 4*v.u.z^10790403 := by
  have h₁ := relax v.deleted v.u.grid.pos (by decide : 10604817 ≤ 10790403)
  have h₂ : p^v.h ≤ v.u.z^10790403 := relax v.u.grid.dimensions.2.1
    v.u.grid.pos (by decide)
  have h₃ := v.low_size
  exact four h₁ h₂ h₃ v.u.grid.pos

theorem elapsed_bound : v.elapsed ≤ 20*v.u.z^26790402 := by
  have h₁ : v.n ≤ v.u.z^26790402 := relax v.u.fitted.enough v.u.grid.pos (by decide : Scale.reserve ≤ 26790402)
  have h₂ := multiply v.u.fitted.enough v.price_bound
    (by decide : Scale.reserve+10790403 = 26790402)
  have h₃ := (Nat.mul_le_mul_right _ v.u.ok.lengthC).trans h₂
  unfold elapsed
  rw [Nat.mul_assoc 4 v.inst.c]
  unfold inst
  omega

theorem charge_bound (j : ℕ) :
    charge v.n v.elapsed j ≤ (21*Scale.factor j)*v.u.z^26790403 := by
  have e := v.u.fitted.charge (i:=26790402) (A:=20) v.elapsed_bound j
  rw [show 26790402+1 = 26790403 by decide] at e
  exact e

end View
end Word3.Resolve

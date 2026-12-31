import BOne.ZeroProbe
import BOne.Rates
import BOne.ScanBounds

/-! A carry-specific physical projection job. The block count is stored
in slot 19 of the relative header. No W1 shift matrix is allocated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
namespace BOne.Physical
open Word3 Word3.Rank Word3.Rank.Deploy BOne.Seven
open BOne.Size (high middle rest level)
variable {p m k B κ g q : ℕ} [Fact p.Prime]

structure Task (p m k B κ g q : ℕ) [Fact p.Prime] where
  n : ℕ
  x : Instance
  s : ℕ
  d : ℕ
  c : Carry.Pattern d
  ready : Size.Input x p m s q n k B κ d g

namespace Task
variable (T : Task p m k B κ g q)

def job : Job p k :=
  ⟨T.x,T.n,κ,g,B,T.d,T.c,high m T.s,middle m T.s,rest m T.s,0,0,T.s⟩
def z := level p m T.s
def amount (i : ℕ) (T : Task p m k B κ g q) := T.z^i

theorem valid : T.job.Valid :=
  ⟨T.ready.admissible,T.ready.base,T.ready.prime,⟨Or.inr T.ready.small,T.ready.big⟩,T.ready.pos⟩

theorem positive : 1 < T.z := T.ready.size.level_gt

theorem cells : T.job.n*p^T.job.h ≤ T.z^memBits := by
  have h := T.ready.size.axis_bounds (a:=highBits) (by decide) (by decide)
  have e := Nat.mul_le_mul T.ready.size.lower_grid h.2
  rw [←pow_add] at e
  exact e

theorem labels : T.job.power ≤ T.z^memBits := by
  have h := T.ready.size.axis_bounds (a:=siteBits) (by decide) (by decide)
  change p^(high m T.s+middle m T.s+rest m T.s) ≤ _
  rw [pow_add,Size.prefix_length]
  have e := Nat.mul_le_mul T.ready.size.digits_range.2 h.2
  rw [←pow_add] at e
  exact e.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt T.positive) (by decide))

theorem shortDim : T.job.dim ≤ (κ+2)*Ram.bits T.n :=
  (Size.width_bound T.ready.base T.ready.small T.ready.size.npos).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem shortBlocks : T.s ≤ Ram.bits T.n := T.ready.size.steps_bound.trans (Nat.le_succ _)

theorem square {i : ℕ} (hi : i ≤ (unit-2)*2) : T.z^i ≤ (T.n+2)^2 := by
  apply (Nat.pow_le_pow_right (Nat.zero_lt_of_lt T.positive) hi).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left (T.ready.size.upper_grid.trans (Nat.le_add_right _ _)) _

theorem absorb (i e : ℕ) (hn : (2*Size.logCost e)^unit ≤ T.n)
    {a : ℕ} (ha : a ≤ (T.z^i+1)*Ram.bits T.n^e) :
    a ≤ T.z^(i+2) := by
  have h : 2*Size.logCost e ≤ T.z :=
    (Nat.pow_le_pow_iff_left (by decide : unit ≠ 0)).mp (hn.trans T.ready.size.lower_grid)
  have h0 : 0 < T.z^i := Nat.pow_pos (Nat.zero_lt_of_lt T.positive)
  apply (ha.trans (Nat.mul_le_mul (by omega : T.z^i+1 ≤ 2*T.z^i) (T.ready.size.width_le e))).trans
  change 2*T.z^i * (Size.logCost e*T.z) ≤ T.z^(i+2)
  calc
    _ = (2*Size.logCost e)*T.z^(i+1) := by rw [pow_succ];ring
    _ ≤ T.z*T.z^(i+1) := Nat.mul_le_mul_right _ h
    _ = _ := (pow_succ' _ _).symm

end Task
end BOne.Physical

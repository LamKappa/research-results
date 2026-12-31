import BOne.AllShifts
import BOne.DenseAlign
import BOne.LedgerRun

/-! Joint allocation and billing for the normalized dense array,
the selected sparse debit, and the final subtraction sweep. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Size.Plan
open Word3 Word3.Ram BOne.Seven BOne.Arrays
variable {κ p m J b : ℕ} [hp : Fact p.Prime] {T : Parameters κ p m J b} (A : Plan T)
open BOne.Emitter
variable {X : Type} {B : Context X} {s n : X → ℕ}
  {D : (x : X) → Seven.Data p m (s x)}

def widthAt (p m : ℕ) [Fact p.Prime] (s : X → ℕ) (x : X) := Emitter.card p m (s x)
def gridFee (p m : ℕ) (s : X → ℕ) (x : X) := level p m (s x) ^ (timeBits+3)
def residual (p m : ℕ) [Fact p.Prime] (s : X → ℕ) (x : X) :=
  widthAt p m s x + (widthAt p m s x + Join.cells p m s x)
def auditCost (p m : ℕ) [Fact p.Prime] (s : X → ℕ) (x : X) :=
  (widthAt p m s x + testCost p m s x) + widthAt p m s x

theorem fee_test (p m : ℕ) (s : X → ℕ) (x : X) :
    testCost p m s x ≤ gridFee p m s x :=
  Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2)) (by decide : timeBits+1 ≤ timeBits+3)

theorem width_tables (x : X) :
    widthAt p m s x ≤ Join.cells p m s x :=
  Emitter.size.trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2))
    (by decide : memBits ≤ memBits+2))

theorem tick_bound (x : X) :
    gridFee p m s x + auditCost p m s x ≤ 4*gridFee p m s x := by
  have p₀ := fee_test p m s x
  have u : widthAt p m s x ≤ gridFee p m s x :=
    (width_tables _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2))
      (by decide : memBits+2 ≤ timeBits+3))
  unfold auditCost
  omega

theorem joint_space (x : X) :
    residual p m s x + Join.cells p m s x ≤ 4*Join.cells p m s x := by
  have h := width_tables (p:=p) (m:=m) (s:=s) x
  unfold residual
  omega

theorem cells_fast (p m : ℕ) (h : Width B s) : NatFast B (Join.cells p m s) :=
  (level_fast p m h).pow (memBits+2)
theorem width_fast (p m : ℕ) [Fact p.Prime] (h : Width B s) : NatFast B (widthAt p m s) :=
  h.capacity (arity p m)
theorem residual_fast (p m : ℕ) [Fact p.Prime] (h : Width B s) : NatFast B (residual p m s) :=
  let a := width_fast p m h
  a.add (a.add (cells_fast p m h))

end BOne.Size.Plan

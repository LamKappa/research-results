import Word3.ColumnBudget
import BOne.TerminalCells

/- Adapted from Word3/ColumnScale.lean, W1. B1 parameter and address specialization. -/

/-! Uniform independent constants for the number of machine words,
    elapsed time and word size on the large branch. All three estimates
    include the complete array of original (possibly repeated) targets. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
namespace BOne.Bins
open Word3
open Word3.Columns
open Word3.Ram Word3.Zero.Low

variable {κ m a p n g K : ℕ}

abbrev Large (κ p m a : ℕ) := {n : ℕ // BOne.Dims.cutoff κ p m a ≤ n}
def dim (κ n : ℕ) := BOne.Dims.internal κ n + 1
def z (p m a n : ℕ) := BOne.Dims.root p m a (BOne.Dims.outer p m a n)

theorem min_stage (κ p m a : ℕ) : 2 ≤ Dims.cutoff κ p m a := by
  unfold Dims.cutoff Size.Parameters.cutoff Size.threshold
  exact le_max_left _ _

theorem digit_small (κ p m a : ℕ) :
    Tiny (fun n : Large κ p m a => n.val) (fun n => dim κ n.val) :=
  ⟨κ+2+1,fun x => by
    have h := Dims.digit_width κ (show 1 < x.val from (min_stage κ p m a).trans x.property)
    have a := fixed (bits_two x.val) (κ+2)
    refine h.trans ?_
    rw [pow_succ]
    exact Nat.mul_le_mul a (Nat.le_succ _)⟩

end BOne.Bins

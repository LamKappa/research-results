import BOne.ColMiddle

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

variable [Fact p.Prime]

theorem clocks (cfg : BOne.Dims.Settings κ p m a) (K : ℕ) :
    ∃ j, ∀ n, BOne.Dims.cutoff κ p m a ≤ n → ∀ U,
      budget κ (high p m a n) (dim κ n) K U (terminalTime n (BOne.Dims.base κ) (κ+2) K)
        ≤ charge n U j := by
  obtain ⟨j,h⟩ := rate_tiny (digit_small κ p m a) (high_small cfg) κ (BOne.Dims.base κ) (κ+2) K
  refine ⟨j,fun n hn U => (budget_bound _ _ _ _ _ _ _ _).trans ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (h ⟨n,hn⟩)

theorem areas (κ p m a K : ℕ) :
    ∃ j, ∀ n, BOne.Dims.cutoff κ p m a ≤ n → ∀ N U, N ≤ U →
      layout (dim κ n) K N U ≤ charge n U j := by
  obtain ⟨j,h⟩ := area_tiny (digit_small κ p m a) K
  refine ⟨j,fun n hn N U hu => (layout_bound hu).trans ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (h ⟨n,hn⟩)

def minWord (κ p m a g K n : ℕ) := inputWords n + 4*n^κ + 2*BOne.Dims.base κ +
    6*dim κ n + p + p^high p m a n +
    (n+2)^Emit.degree 0 (κ+2) (2*BOne.Dims.base κ-1) (2*BOne.Dims.base κ-1) (g+1) K

theorem words (cfg : BOne.Dims.Settings κ p m a) (g K : ℕ) :
    ∃ j, ∀ n, BOne.Dims.cutoff κ p m a ≤ n → minWord κ p m a g K n ≤ (n+2)^j := by
  let N := fun n : Large κ p m a => n.val
  have f : Bound N N := ⟨1,fun n => by rw [Nat.pow_one]; exact Nat.le_add_right _ _⟩
  have r := (Bound.const N 4).add ((Bound.const N 5).mul f)
  have b := (Bound.const N 4).mul (f.pow κ)
  have t := (Bound.const N 6).mul (digit_small κ p m a).bound
  have h : Bound N (fun n => p ^ high p m a n.val) := ⟨2,fun n => p_high cfg n.property⟩
  have z' := (f.add (Bound.const N 2)).pow
    (Emit.degree 0 (κ+2) (2*BOne.Dims.base κ-1) (2*BOne.Dims.base κ-1) (g+1) K)
  obtain ⟨j,hj⟩ := (((((r.add b).add (Bound.const N (2*BOne.Dims.base κ))).add t).add
    (Bound.const N p)).add h).add z'
  exact ⟨j,fun n hn => hj ⟨n,hn⟩⟩

omit [Fact p.Prime] in
theorem register {s w : ℕ} (hs : s ≤ w) (hw : minWord κ p m a g K n ≤ w) :
    RegisterCap s w n κ (BOne.Dims.base κ) p (high p m a n) (BOne.Dims.internal κ n) ∧
    (n+2)^Emit.degree 0 (κ+2) (2*BOne.Dims.base κ-1) (2*BOne.Dims.base κ-1) (g+1) K ≤ w := by
  unfold minWord dim at hw
  exact ⟨⟨⟨hs,by omega,by omega,by omega⟩,by omega,by omega,by omega⟩, by omega⟩

end BOne.Bins

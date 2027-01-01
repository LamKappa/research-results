import RP.SF165LP.SparTree
import RP.SF165LP.SparClean

/-! An explicit sparse presentation of the same LP. It is valid at
every real and rational assignment on the original column names. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

def factor (n : ℕ) := 2 * (25 + multiplier n)

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : Front E D) (av : Finset E → ℚ) (es : List E)

def sparse (n : ℕ) : Problem E D := clean (blockMatrix g a av es n)

theorem real_rows (n : ℕ) (z : Key E D → ℝ) :
    RealHolds (sparse g a av es n).rows z ↔ RealHolds (matrix g a av es n).rows z :=
  (real_strip _ z).trans (real_blockMatrix g a av es n z)

theorem rat_rows (n : ℕ) (z : Values E D) :
    holds (sparse g a av es n).rows z ↔ holds (matrix g a av es n).rows z :=
  (rat_iff_real _ z).trans ((real_rows g a av es n _).trans (rat_iff_real _ z).symm)

theorem real_objective (n : ℕ) (z : Key E D → ℝ) :
    (sparse g a av es n).minimize.real z = (matrix g a av es n).minimize.real z :=
  real_trim _ z

theorem rat_objective (n : ℕ) (z : Values E D) :
    (sparse g a av es n).minimize.eval z = (matrix g a av es n).minimize.eval z :=
  eval_trim _ z

theorem real_costs (n : ℕ) :
    realCosts (sparse g a av es n) = realCosts (matrix g a av es n) := by
  ext c
  simp only [realCosts,Set.mem_ofPred_eq,real_rows,real_objective]

theorem rat_costs (n : ℕ) :
    ValuesOf (sparse g a av es n) = ValuesOf (matrix g a av es n) := by
  ext c
  simp only [ValuesOf,Set.mem_ofPred_eq,rat_rows,rat_objective]

theorem nonzero (n : ℕ) : ∀ w ∈ terms (sparse g a av es n), w.2 ≠ 0 :=
  no_zero _

theorem quadratic (n : ℕ) :
    budget (sparse g a av es n) ≤
      factor n * (1 + Fintype.card V + Fintype.card E + Fintype.card D)^2 := by
  rw [factor,Nat.mul_assoc]
  exact (budget_le _).trans (Nat.mul_le_mul_left _ (size_blockMatrix g a av es n))

/-- Explicit inequality count, variable count and coefficient occurrences
on both sides plus the objective. No zero coefficients are counted. -/
theorem dimensions (n : ℕ) :
    let M := sparse g a av es n
    M.rows.length + Solver.numberOfTerms M.rows + M.minimize.terms.length + (columns M).card ≤
      factor n * (1 + Fintype.card V + Fintype.card E + Fintype.card D)^2 := by
  have hb := quadratic g a av es n
  dsimp only
  rw [← terms_eq]
  rw [budget,terms,List.length_append] at hb
  omega

section Input
variable {k : ℕ} (s : Input.Instance k)

theorem instance_bound (b : Front s.ID s.Name) (u : Finset s.ID → ℚ)
    (l : List s.ID) (n : ℕ) :
    budget (sparse s.core b u l n) ≤
      (factor n * 9) * (s.edges.length + s.needs.length + 1)^2 := by
  have h := quadratic s.core b u l n
  simp only [Input.Instance.ID,Input.Instance.Name,Fintype.card_fin] at h
  apply h.trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show (9 : ℕ) = 3^2 by decide,← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have ht := s.point_count
  omega

end Input
end
end R65.Journal.Spar

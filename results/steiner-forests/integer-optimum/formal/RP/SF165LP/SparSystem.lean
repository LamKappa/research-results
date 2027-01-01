import RP.SF165LP.Sparse
import RP.SF165LP.Inputs

/-! Instantiation at the public program and the actual listed endpoints.
The graph-independent coefficient includes every slot at the fixed depth. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Tempo.Source
open scoped Classical

def compact {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D]
    [QCode V] [QCode E] [QCode D] (g : Net V E D) : R67.Matrix.Problem E D :=
  sparse g (ledger g) (avg g) (Orders.order E) (R65.depth Sale.M)

def compressed (s : Sheet) : R67.Matrix.Problem s.a.ID s.a.Name := compact s.a.core

def coefficient : ℕ := factor (R65.depth Sale.M) * 9

variable (s : Sheet)

theorem sheet_bound : budget (compressed s) ≤
    coefficient * (s.a.edges.length + s.a.needs.length + 1)^2 :=
  instance_bound s.a (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID) (R65.depth Sale.M)

theorem sheet_nonzero : ∀ w ∈ terms (compressed s), w.2 ≠ 0 :=
  nonzero s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID) (R65.depth Sale.M)

theorem sheet_real_rows (z : Key s.a.ID s.a.Name → ℝ) :
    RealHolds (compressed s).rows z ↔ RealHolds (Journal.system s).rows z :=
  real_rows s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID) (R65.depth Sale.M) z

theorem sheet_rat_rows (z : Values s.a.ID s.a.Name) :
    holds (compressed s).rows z ↔ holds (Journal.system s).rows z :=
  rat_rows s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID) (R65.depth Sale.M) z

theorem sheet_real_objective (z : Key s.a.ID s.a.Name → ℝ) :
    (compressed s).minimize.real z = (Journal.system s).minimize.real z :=
  real_objective s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID)
    (R65.depth Sale.M) z

theorem sheet_rat_objective (z : Values s.a.ID s.a.Name) :
    (compressed s).minimize.eval z = (Journal.system s).minimize.eval z :=
  rat_objective s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID)
    (R65.depth Sale.M) z

theorem sheet_real_costs : realCosts (compressed s) = realCosts (Journal.system s) :=
  real_costs s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID) (R65.depth Sale.M)

theorem sheet_rat_costs : ValuesOf (compressed s) = ValuesOf (Journal.system s) :=
  rat_costs s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID) (R65.depth Sale.M)

/-- The occurrences include all terms in inequalities and all objective
terms. Each variable contributes just once to the distinct column count. -/
theorem sheet_dimensions :
    (compressed s).rows.length + Solver.numberOfTerms (compressed s).rows +
      (compressed s).minimize.terms.length + (columns (compressed s)).card ≤
      coefficient * (s.a.edges.length + s.a.needs.length + 1)^2 := by
  have hb := sheet_bound s
  rw [budget,terms,List.length_append] at hb
  rw [← terms_eq]
  exact le_trans (le_of_eq (by ac_rfl)) hb

end
end R65.Journal.Spar

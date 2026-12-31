import RP.SF165.App.Theorem

/-!
Deterministic Steiner Forest on arbitrary nonnegative rational multigraphs
with a list of mandatory vertex pairs. Every list position is a separate ID.

The actual solver is R65.App.concrete. The first formulation compares its
original-edge bill with every feasible competitor, including competitors
with cycles. The second uses the integral optimum. The bit machine and
input encoding are shared with the joint arithmetic trace in R65.execution.
-/
namespace R65
open Tempo.Source

theorem steiner_forest :
    ∃ cmd : Tempo.Stack.Cmd, ∃ k : ℕ, ∀ s : Sheet,
      Tempo.Stack.Complete cmd (Tempo.Stack.encode s.supply)
        (Tempo.Stack.encode (QCode.word (App.concrete s)))
        (((Tempo.Stack.encode s.supply).length+2)^k) ∧
      (App.concrete s = none ↔ ¬∃ F, ∀ d : s.a.Name,
        s.a.graph.walk F (s.a.needs.get d).1 (s.a.needs.get d).2) ∧
      ∀ A, App.concrete s = some A →
        (∀ d : s.a.Name,s.a.graph.walk A (s.a.needs.get d).1 (s.a.needs.get d).2) ∧
        s.a.graph.forest A ∧
        (∀ F, (∀ d : s.a.Name,s.a.graph.walk F (s.a.needs.get d).1 (s.a.needs.get d).2) →
          10000*s.a.graph.bill A ≤ 16563*s.a.graph.bill F) ∧
        (s.a.graph.opt ∅ = 0 → s.a.graph.bill A=0) :=
  c21_physical

theorem optimum (s : Sheet) :
    (App.concrete s=none ↔ ¬∃ F,s.a.graph.serves F) ∧
    ∀ A,App.concrete s=some A →
      s.a.graph.serves A ∧ s.a.graph.forest A ∧
      s.a.graph.bill A ≤ (16563/10000)*s.a.graph.opt ∅ ∧
      (s.a.graph.opt ∅=0 → s.a.graph.bill A=0) :=
  explicitly c21_ratio s

theorem complete : Problem (16563/10000) := c21

end R65

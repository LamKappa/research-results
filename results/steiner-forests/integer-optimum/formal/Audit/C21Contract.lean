import Candidate

/- Independent type boundary for the finite, indexed, nonnegative rational
Steiner Forest task. The review adds no proof to the submitted development.
It uses the existing public coding and the primitive five-stack transition
relation. Cost and connectivity are read directly from the input lists. -/
namespace IndependentC21

open Finset Tempo.Stack
noncomputable section

abbrev Input := Tempo.Source.Sheet
abbrev EdgeIndex (x : Input) := Fin x.a.edges.length
abbrev Requirement (x : Input) := Fin x.a.needs.length
abbrev Output (x : Input) := Option (Finset (EdgeIndex x))
abbrev Rule := (x : Input) → Output x

def physical (x : Input) : Research.PhysicalGraph (Fin x.n) (EdgeIndex x) :=
  ⟨fun j => ((x.a.edges.get j).left, (x.a.edges.get j).right)⟩

def connected (x : Input) (E : Finset (EdgeIndex x)) (s t : Fin x.n) : Prop :=
  (physical x).Reach (fun i => decide (i ∈ E)) s t

def servesAll (x : Input) (E : Finset (EdgeIndex x)) : Prop :=
  ∀ d : Requirement x,
    connected x E (x.a.needs.get d).1 (x.a.needs.get d).2

def acyclic (x : Input) (E : Finset (EdgeIndex x)) : Prop :=
  ∀ j ∈ E, ¬ connected x (E.erase j) (x.a.edges.get j).left (x.a.edges.get j).right

def amountPaid (x : Input) (E : Finset (EdgeIndex x)) : ℚ :=
  ∑ j ∈ E, ((x.a.edges.get j).num : ℚ) /
    (((x.a.edges.get j).pred + 1 : ℕ) : ℚ)

def inputTape (x : Input) : List Bool :=
  (Tempo.Bin.enc (QCode.word (x.n, (x.a.edges, x.a.needs)))).wire

def outputTape (x : Input) (o : Output x) : List Bool :=
  (Tempo.Bin.enc (QCode.word o)).wire

def clean (t : List Bool) : Store := ⟨t, [], [], [], []⟩

def executes (cmd : Cmd) (power : ℕ) (x : Input) (o : Output x) : Prop :=
  ∃ steps : ℕ,
    Run cmd (clean (inputTape x)) (clean (outputTape x o)) steps ∧
    (inputTape x).length + steps + (outputTape x o).length ≤
      ((inputTape x).length + 2)^power

/-- The comparison below does not use any definition of optimality.
In particular F ranges over every feasible set of original IDs. -/
def againstEveryFeasible (x : Input) (A : Finset (EdgeIndex x)) : Prop :=
  ∀ F : Finset (EdgeIndex x), servesAll x F →
    10000 * amountPaid x A ≤ 16563 * amountPaid x F

def submittedProgram (f : Rule) : Prop :=
  ∃ cmd : Cmd, ∃ power : ℕ, ∀ x : Input,
    executes cmd power x (f x) ∧
    (f x = none ↔ ¬∃ F : Finset (EdgeIndex x), servesAll x F) ∧
    ∀ A : Finset (EdgeIndex x), f x = some A →
      servesAll x A ∧ acyclic x A ∧ againstEveryFeasible x A ∧
      (x.a.graph.opt ∅ = 0 → amountPaid x A = 0)

def directOptimum (f : Rule) : Prop :=
  ∀ x : Input,
    (f x = none ↔ ¬∃ F : Finset (EdgeIndex x), servesAll x F) ∧
    ∀ A : Finset (EdgeIndex x), f x = some A →
      servesAll x A ∧ acyclic x A ∧
        amountPaid x A ≤ (16563/10000 : ℚ) * x.a.graph.opt ∅ ∧
        (x.a.graph.opt ∅ = 0 → amountPaid x A = 0)

def timeBound (f : Rule) : Prop :=
  ∃ cmd : Cmd, ∃ power : ℕ, ∀ x : Input, executes cmd power x (f x)

#check (R65.steiner_forest : submittedProgram R65.App.concrete)
#check (R65.c21_physical : submittedProgram R65.App.concrete)
#check (R65.optimum : directOptimum R65.App.concrete)
#check (R65.App.concrete_bits : timeBound R65.App.concrete)
#check (R65.execution : Tempo.Joint.Operational
  Tempo.Source.Sheet.count Tempo.Source.Sheet.bits
  (fun x : Input => QCode.word (x.n, (x.a.edges, x.a.needs)))
  (fun x => QCode.word (R65.App.concrete x)))
#check (R65.c21_ratio : R65.Correct (16563/10000) R65.App.concrete)
#check (R65.income_ledger : R65.Ledger.Earns)
#check (R65.full_procurement : R65.App.Funds R65.Rate.p3)
#check (R65.c21 : R65.Target)
#check (R65.complete : R65.Target)

end
end IndependentC21

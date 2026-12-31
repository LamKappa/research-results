import Candidate

/- An audit corollary of the frozen submission. Candidate does not import this file.
   The observable guarantee mentions neither an optimum nor the solver function.
   It relates the unique final store of the machine to the raw physical graph. -/
namespace C21TraceAudit
open Tempo.Stack
open Tempo.Source

abbrev Choice (s : Sheet) := Finset (Fin s.a.edges.length)
abbrev Reply (s : Sheet) := Option (Choice s)
def tapeIn (s : Sheet) := encode (QCode.word (s.n, (s.a.edges, s.a.needs)))
def tapeOut (s : Sheet) (q : Reply s) := encode (QCode.word q)
def clean (w : List Bool) : Store := ⟨w, [], [], [], []⟩

def endpoints (s : Sheet) (j : Fin s.a.edges.length) :=
  ((s.a.edges.get j).left,(s.a.edges.get j).right)
def reaches (s : Sheet) (A : Choice s) : Fin s.n → Fin s.n → Prop :=
  (Research.PhysicalGraph.mk (endpoints s)).Reach (fun j => decide (j ∈ A))
def feasible (s : Sheet) (A : Choice s) :=
  ∀ j : Fin s.a.needs.length, reaches s A (s.a.needs.get j).1 (s.a.needs.get j).2
def acyclic (s : Sheet) (A : Choice s) :=
  ∀ e ∈ A, ¬ reaches s (A.erase e) (endpoints s e).1 (endpoints s e).2
def cost (s : Sheet) (A : Choice s) : ℚ :=
  ∑ e ∈ A, ((s.a.edges.get e).num : ℚ) / (((s.a.edges.get e).pred + 1 : ℕ) : ℚ)

def acceptable (s : Sheet) (q : Reply s) :=
  (q = none ↔ ¬∃ F, feasible s F) ∧
  ∀ A, q = some A → feasible s A ∧ acyclic s A ∧
    (∀ F, feasible s F → 10000 * cost s A ≤ 16563 * cost s F) ∧
    (cost s A = 0 ↔ ∃ F, feasible s F ∧ cost s F = 0)

theorem tapeIn_separates : Function.Injective tapeIn := by
  intro s r h
  exact Sheet.same (Tempo.Bin.inj_wire h)

theorem tapeOut_separates (s : Sheet) : Function.Injective (tapeOut s) := by
  intro a b h
  exact QCode.sep (Tempo.Bin.inj_wire h)

theorem answers (s : Sheet) : acceptable s (R65.App.concrete s) := by
  obtain ⟨_,_,all⟩ := R65.steiner_forest
  obtain ⟨_,no,yes⟩ := all s
  refine ⟨no,?_⟩
  intro A ha
  obtain ⟨hs,hf,hc,_⟩ := yes A ha
  refine ⟨hs,hf,hc,fun h => ⟨A,hs,h⟩,?_⟩
  rintro ⟨F,hF,hz⟩
  have bound : 10000 * cost s A ≤ 16563 * cost s F := hc F hF
  have lo : 0 ≤ cost s A := s.a.graph.bill_nn A
  linarith only [bound,hz,lo]

/-- A single command, with the same answer on every terminating execution.
    Totality is stated separately so the second clause cannot be vacuous. -/
theorem all_traces :
    ∃ cmd : Cmd, ∃ k : ℕ, ∀ s : Sheet,
      (∃ final t, Run cmd (clean (tapeIn s)) final t) ∧
      ∀ final t, Run cmd (clean (tapeIn s)) final t →
        ∃ q : Reply s, final = clean (tapeOut s q) ∧
           (∀ r : Reply s, final = clean (tapeOut s r) → r = q) ∧
           (tapeIn s).length + t + (tapeOut s q).length ≤
             min ((s.bits+2)^k) (((tapeIn s).length+2)^k) ∧ acceptable s q := by
  obtain ⟨_,c,_,_,k,hc⟩ := R65.execution
  refine ⟨lower c,k,?_⟩
  intro s
  obtain ⟨_,_,_,n,hr,ht⟩ := hc s
  refine ⟨⟨_,n,hr⟩,?_⟩
  intro final t h
  obtain ⟨eq,et⟩ := h.unique hr
  subst t
  refine ⟨R65.App.concrete s,eq,?_,ht,answers s⟩
  intro r er
  exact tapeOut_separates s (congrArg Store.a (er.symm.trans eq))

#print axioms tapeIn_separates
#print axioms tapeOut_separates
#print axioms answers
#print axioms all_traces
end C21TraceAudit

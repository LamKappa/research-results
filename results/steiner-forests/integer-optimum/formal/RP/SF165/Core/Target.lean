import RP.SF167.SyncFinal
import RP.SF165.Core.Params

/-! The checked model used for the new claim. No LP output or sampler is
required by the integer theorem. The report is an option of a set of original
edge indices, with a separate condition for infeasibility. -/
namespace R65
open R67 R67.Input QCode Tempo.Source

abbrev Solver := (s : Sheet) → Option (Finset s.a.ID)

def Correct (c : ℚ) (f : Solver) :=
  ∀ s : Sheet, s.a.graph.returned (f s) c

/-- A fixed five-stack program, for all input sizes. No hint or program
parameter dependent on the instance is included in the supplied word. -/
def Bounded (f : Solver) :=
  ∃ cmd : Tempo.Stack.Cmd, ∃ k : ℕ, ∀ s : Sheet,
    Tempo.Stack.Complete cmd (Tempo.Stack.encode s.supply)
      (Tempo.Stack.encode (word (f s))) (((Tempo.Stack.encode s.supply).length+2)^k)

def Problem (c : ℚ) : Prop := ∃ f : Solver, Correct c f ∧ Bounded f

def Target : Prop := Problem (16563/10000)

theorem explicitly {c : ℚ} {f : Solver} (valid : Correct c f) (s : Sheet) :
    (f s = none ↔ ¬ ∃ F, ∀ d : s.a.Name,
      s.a.graph.walk F (s.a.needs.get d).1 (s.a.needs.get d).2) ∧
    ∀ A, f s = some A →
      (∀ d : s.a.Name, s.a.graph.walk A (s.a.needs.get d).1 (s.a.needs.get d).2) ∧
      s.a.graph.forest A ∧ s.a.graph.bill A ≤ c*s.a.graph.opt ∅ ∧
      (s.a.graph.opt ∅ = 0 → s.a.graph.bill A = 0) := by
  have h := valid s
  cases he : f s with
  | none =>
    rw [he,Net.returned] at h
    exact ⟨iff_of_true rfl h,fun _ h' => by cases h'⟩
  | some A =>
    rw [he,Net.returned] at h
    exact ⟨iff_of_false (by simp) (fun hn => hn ⟨A,h.1⟩),
      fun _ heq => Option.some.inj heq ▸ h⟩

theorem bounded_of_operational (f : Solver)
    (h : Tempo.Joint.Operational Sheet.count Sheet.bits Sheet.supply (fun p => word (f p))) :
    Bounded f := by
  obtain ⟨_,c,_,_,k,hc⟩ := h
  exact ⟨Tempo.Stack.lower c,k,fun s => Tempo.Stack.more (hc s).2.2.2 (min_le_right ..)⟩

theorem baseline : Problem (33567/20000) :=
  ⟨Sheet.answer,Sheet.sound,bounded_of_operational Sheet.answer Tempo.Joint.deterministic⟩

end R65

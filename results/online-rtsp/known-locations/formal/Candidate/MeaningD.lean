import Candidate.EndToEndD
import Candidate.ExecutionCausal
import Candidate.PhysicalInfimum

namespace OnlineRTSP

/-- The same buffer machine supplies each individual action and the
    feasible, priced closed log. Comparisons include arbitrary waits. -/
def ClosedExecution {k : Nat} (vm : Machine) (q : Poly) (p : Policy k) :=
  ∀ {n : Nat} (d : Data n) (s : Seed k),
    Knows (p d s) ∧ ∀ r,Valid r→
      ∃ ticks,Execution vm d s r 0 (p d s r) ticks ∧ k+ticks≤q.atN (inputBits d r) ∧
        Timely 0 (p d s r) ∧ Feasible d r (realize (p d s r))

theorem same_execution {k : Nat} {vm : Machine} {q : Poly} {p : Policy k}
    (a : CorrectRuns vm q p) : ClosedExecution vm q p := by
  intro n d s
  have apply0 := (a d).2 s
  refine ⟨runs_causal apply0,?_⟩
  intro r good
  obtain ⟨ticks,w,c⟩ := apply0 r good
  exact ⟨ticks,w,c,w.ordered Rat.le_refl,(a d).1.2 _ _ good⟩

def OriginalComparison (p : Policy 0) :=
  ∀ {n : Nat} (d : Data n) (r : Calendar n),Valid r→
    (∃ xs,Feasible d r xs ∧ elapsed d xs=OPT d r) ∧
    ∀ s, makespan d (p d s r) ≤ (219/100)*OPT d r ∧
      ∀ c : TimeCut,(∀ a b,a≤b→c b→c a)→HasCompletion d r c→
        c (100/219*makespan d (p d s r))

theorem original_comparison {p : Policy 0}
    (a : ∀ {n : Nat} (d : Data n), BoundEach d (p d) (219/100)) :
    OriginalComparison p := by
  intro n d r good
  obtain ⟨_,out,least⟩ := offline_lower_all d r
  refine ⟨out,?_⟩
  intro s
  have u : makespan d (p d s r)≤(219/100)*OPT d r := a d r good s
  exact ⟨u,fun c mono travel => mono _ _ (by grind) (least c mono travel)⟩

def DeterministicRun (p : Policy 0) :=
  ∃ vm q, CorrectRuns vm q p ∧ ClosedExecution vm q p ∧
    (∀ {n : Nat} (d : Data n), BoundEach d (p d) (219/100)) ∧ OriginalComparison p

theorem checked_run {g : Enclose.Book} (book : Enclose.ClosedBook g)
    (fees : Deterministic.entireD=true) :
    DeterministicRun (Controller.completeD Geo.layers g) := by
  obtain ⟨vm,q,a,b⟩ := Bit.one_D_machine (J:=Geo.layers) book fees (by decide +kernel)
  exact ⟨vm,q,a,same_execution a,b,original_comparison b⟩

theorem deterministic_of_run {p : Policy 0} (a : DeterministicRun p) :
    DeterministicTheorem := by
  obtain ⟨vm,q,actual,_,ratio,_⟩ := a
  exact ⟨vm,q,p,actual,ratio⟩

end OnlineRTSP


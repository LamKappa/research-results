import RP.SF165.App.Concrete

/-! A formulation on the input lists without any optimization oracle.
Each purchase and each request is identified by its position in a list.
Zero cost and impossibility lead to different outputs. -/
namespace R65
open R67 Tempo.Source
open scoped Classical
noncomputable section

theorem execution : Tempo.Joint.Operational Sheet.count Sheet.bits Sheet.supply
    (fun s => QCode.word (App.concrete s)) := by
  apply Tempo.Joint.Strong.lowered _ (Sheet.uniform .limbs)
  refine Tempo.Joint.same_program (Sheet.uniform .cells) (Sheet.uniform .limbs) ?_
  have hg := Tempo.Joint.allGraphs (I:=Sheet × Tempo.Scale) Prod.snd Prod.fst
  have hm : FastRule (App.algorithm Rate.p3 App.span) :=
    App.Cost.fast Rate.p3 App.span App.allQueries
  exact (hg.finish (levelsReady hm hg hg.free (R65.depth Sale.M))).use

def Answers (s : Sheet) (B : Finset s.a.ID) :=
  ∀ d : s.a.Name,s.a.graph.walk B (s.a.needs.get d).1 (s.a.needs.get d).2

def Physical (s : Sheet) (out : Option (Finset s.a.ID)) :=
  (out=none ↔ ¬∃ F,Answers s F) ∧
  ∀ A,out=some A →
    Answers s A ∧ s.a.graph.forest A ∧
    (∀ F,Answers s F → 10000*s.a.graph.bill A ≤ 16563*s.a.graph.bill F) ∧
    (s.a.graph.opt ∅=0 → s.a.graph.bill A=0)

theorem physical {f : Solver} (h : Correct (16563/10000) f) (s : Sheet) :
    Physical s (f s) := by
  obtain ⟨h₀,h₁⟩ := explicitly h s
  refine ⟨h₀,?_⟩
  intro A ha
  obtain ⟨hs,hf,hc,hz⟩ := h₁ A ha
  refine ⟨hs,hf,?_,hz⟩
  intro F hF
  have ht : s.a.graph.completes ∅ F := by
    rw [Net.completes,Finset.empty_union]
    exact hF
  linarith only [hc,s.a.graph.opt_le ht]

/-- The specification quantifies over all finite graphs and all legal
comparison forests, after the controller and its exponent are fixed.
The commands also charge input and output transfers. -/
def AllInputs (f : Solver) :=
  ∃ cmd : Tempo.Stack.Cmd,∃ k : ℕ,∀ s : Sheet,
    Tempo.Stack.Complete cmd (Tempo.Stack.encode s.supply)
      (Tempo.Stack.encode (QCode.word (f s))) (((Tempo.Stack.encode s.supply).length+2)^k) ∧
      Physical s (f s)

theorem together {f : Solver} (h : Correct (16563/10000) f) (hb : Bounded f) :
    AllInputs f := by
  obtain ⟨cmd,k,hx⟩ := hb
  exact ⟨cmd,k,fun s => ⟨hx s,physical h s⟩⟩

theorem recover {f : Solver} (ha : AllInputs f) : Correct (16563/10000) f ∧ Bounded f := by
  obtain ⟨cmd,k,hx⟩ := ha
  refine ⟨?_,cmd,k,fun s => (hx s).1⟩
  intro s
  obtain ⟨h₀,h₁⟩ := (hx s).2
  cases he : f s with
  | none => exact h₀.mp he
  | some A =>
    obtain ⟨hs,hf,hc,hz⟩ := h₁ A he
    have hp := s.a.graph.possible_iff.mpr ⟨A,hs⟩
    obtain ⟨F,hF,hcost⟩ := s.a.graph.optimal_minimal hp ∅
    have ht := hF.serves
    rw [Net.completes,Finset.empty_union] at ht
    refine ⟨hs,hf,?_,hz⟩
    linarith only [hc F ht,hcost]

end
end R65

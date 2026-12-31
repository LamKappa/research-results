import RP.SF165.Core.Decision

/-! A uniform compiler wrapper for a fixed-depth menu whose stop and
purchases are computable from the graph and actual prefix. No billing
assumption on an abstract recursion tree suffices here. -/
namespace R65
open R67 Finset QCode Tempo Tempo.Joint Tempo.Source
noncomputable section
variable {M : ℕ}

abbrev Rule (M : ℕ) := ∀ {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D],
  Net V E D → Finset E → Offer E M

def Valid (q : Rule M) : Prop :=
  ∀ {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D),
      g.possible → ∀ P : Finset E, g.free ⊆ P → (q g P).Good g P

def FastRule (q : Rule M) : Prop :=
  ∀ {I : Type} {V E D : I → Type} [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    {m : I → Scale} {x : I → Word}
    {g : ∀ i,Net (V i) (E i) (D i)} {P : ∀ i, Finset (E i)},
    Joint.Given m x g → Joint.Ready m x P →
    Joint.Ready m x (fun i => (q (g i) (P i)).stop) ∧
    Joint.CanCall m x (fun i => (q (g i) (P i)).take)

def paper (q : Rule M) : R65.Solver :=
  fun s => solve s.a.core (Orders.order s.a.ID) (q s.a.core)

theorem proved {q : Rule M} (hm : 0 < M) (hq : Valid q) :
    Correct (16563/10000) (paper q) :=
  fun s => restore s.a _ (finish s.a.core _ _ hm (Orders.listed _) (hq _))

theorem levelsReady {q : Rule M} (ht : FastRule q)
    {I : Type} {V E D : I → Type} [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    {m : I → Scale} {x : I → Word} {g : ∀ i,Net (V i) (E i) (D i)} {P : ∀ i, Finset (E i)}
    (hg : Joint.Given m x g) (hp : Joint.Ready m x P) (n : ℕ) :
    Joint.Ready m x (fun i => answer (g i) (Orders.order (E i)) (q (g i)) (P i) n) := by
  induction n generalizing I with
  | zero => exact hg.ordinary hp
  | succ n ih =>
    let f := fun (i:I) (t:R65.Slot M) =>
      let B := (q (g i) (P i)).take t
      B ∪ answer (g i) (Orders.order (E i)) (q (g i)) (P i ∪ B) n
    have hx : Joint.Ready m x (fun i => List.ofFn (f i)) := by
      apply (Joint.Meter.fixed m x (bins M^3)).ofFn
      intro J j y r t hw
      have he := (ht hg hp).2 r t hw
      exact he.union (ih (hg.via r) ((hp.via r).union he))
    exact (hg.cheapest hx (ht hg hp).1).change fun _ => (unfold_step ..).symm

theorem fast {q : Rule M} (ht : FastRule q) : Bounded (paper q) := by
  apply bounded_of_operational
  apply Joint.Strong.lowered _ (Sheet.uniform .limbs)
  refine Joint.same_program (Sheet.uniform .cells) (Sheet.uniform .limbs) ?_
  have hg := Joint.allGraphs (I:=Sheet × Scale) Prod.snd Prod.fst
  exact (hg.finish (levelsReady ht hg hg.free (R65.depth M))).use

theorem close {q : Rule M} (hm : 0 < M) (hv : Valid q) (ht : FastRule q) : Target :=
  ⟨paper q,proved hm hv,fast ht⟩

end
end R65

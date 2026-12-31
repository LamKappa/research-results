import RP.SF165.Public.Frame
import RP.SF165.Stop.FastProgram

namespace R65.App
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}

variable [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E]
variable {x : Exposure} {S : Finset E} {hp : (g.labels P h).Nonempty}

variable {k : ℕ}

def halt (g : Net V E D) (P : Finset E) (h : History E) (k : ℕ) :=
  Stop.stop g P h (Public.award g P h) (Public.priorityKey g P h) k

omit [DecidableEq D] [QCode V] [QCode E] [Fintype E] in
theorem primary (hh : g.Progress P g.cost h) : Stop.Priority g (Stop.points (Public.award g P h))
    (Public.priorityKey g P h) P h (Public.seats g P h) (Public.award g P h) :=
  Public.priority hh _

omit [DecidableEq D] in
theorem actual (hh : g.Progress P g.cost h) (k : ℕ) :
    g.completes P (halt g P h k) ∧ g.bill (halt g P h k) ≤ 2*g.volume h P :=
  Stop.feasible hh (primary hh).roster _ _

omit [DecidableEq D] [QCode V] [QCode E] in
theorem fullRoster (hh : g.Progress P g.cost h) (hz : g.free ⊆ P) :
    Stop.points (Public.award g P h) = Public.seats g P h := by
  have hρ : ∀ a ∈ Tempo.Sweep.report h P (0:ℚ),Public.Stable g (Public.lastName g P h) a.1 := by
    rintro ⟨Q,i,t,s⟩ hm
    exact Public.stable hm
  ext v
  rw [Stop.points,mem_filter,and_iff_right (mem_univ v)]
  exact ⟨fun h => by
    by_contra hn
    exact h.ne' ((g.prize_balance (primary hh).roster).2.1 v hn),
    Public.initial_positive hh hz hρ⟩

end
end R65.App

namespace R65.App.Cost
open Tempo (Scale Word)
open Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)} {h : ∀ i,History (E i)}
    {d : ∀ i,D i}
    {s : ∀ i,Mask (D i) → ℚ}
variable (hh : Tempo.Joint.Public m x g P h)
include hh

omit [∀ i,DecidableEq (D i)] in
theorem halt_word (k : ℕ) : Ready m x (fun i => halt (g i) (P i) (h i) k) := by
  have hw := R65.Public.Cost.values hh.graph hh.trace
  exact Stop.Fast.program hh
    (hh.graph.points.table (R65.Public.Cost.credits hh.graph hw hh.trace))
    (hh.graph.points.table (R65.Public.Cost.rates hh.graph hw)) k

end
end R65.App.Cost

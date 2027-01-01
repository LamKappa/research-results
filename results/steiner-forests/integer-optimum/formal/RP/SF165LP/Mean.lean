import RP.SF165.Public.Frame
import RP.SF165.Stop.Program

/-! The LP coefficient is the expected terminal charge before replay.
The two weights in Units.measure are applied to outcome labels. Equal
successors are counted with their full multiplicity. -/

namespace R65.Journal
noncomputable section
open Finset R67 R67.Net R65.Stop
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] [QCode E]

/-- Trial edges, the current peak of each declared class, and fresh prizes. -/
def terminalCharge (d : Domain V E D) (s : State V E) : ℚ :=
  d.g.bill s.1.1 + d.low s + Units.mass d.p (d.fresh s)

/-- At each node use the actual state to compute the next batch for each draw. -/
def trialMean (d : Domain V E D) (k : ℕ) : ℕ → ℕ → State V E → ℚ
  | _, 0, s => terminalCharge d s
  | t, n+1, s => Units.measure.eval fun j =>
      trialMean d k (t+1) n (d.next k t s j)

variable [Fintype E] [Fintype D] [QCode D]

/-- The public stopping coefficient of the prefix LP. -/
def mean (g : Net V E D) (P : Finset E) (h : History E) (k : ℕ) : ℚ :=
  let d := problem g P h (Public.award g P h) (Public.priorityKey g P h)
  trialMean d k 0 Cfg.N d.start

end
end R65.Journal

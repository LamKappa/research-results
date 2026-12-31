import RP.SF167.ActualPath
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}
variable (hr : g.Roster P h S p) {Y : ℚ} {n : ℕ}
variable [Fintype E]


/-- Data held by the high alternative. All of it is chosen from the graph
and old growth before specifying the comparison forest. -/
structure HighRun (P : Finset E) (h : History E) where
  names : Finset V
  prizes : V → ℚ
  record : g.Roster P h names prizes
  scans : g.Scans record
  path : g.Stages record scans

theorem high_exists (hh : g.Progress P g.cost h) : Nonempty (g.HighRun P h) := by
  obtain ⟨S,p,hs⟩ := g.roster_exists hh
  obtain ⟨a⟩ := g.stages_exist hs (g.exactScans hs)
  exact ⟨⟨S,p,hs,_,a⟩⟩

namespace HighRun

variable {g} (a : g.HighRun P h)
def actual := g.stopAt a.record a.path

def price (hh : g.Progress P g.cost h) : PricePath (g.volume h P) (g.bill a.actual) :=
  g.actual_path a.record hh a.path

theorem feasible (hh : g.Progress P g.cost h) :
    g.completes P a.actual ∧ g.bill a.actual ≤ 2*g.volume h P := g.stopAt_total a.record hh a.path

theorem analysis (hh : g.Progress P g.cost h) (hf : g.completes P F) :
    ∃ K Y, g.Groups P h a.names a.prizes (realIds V (P ∪ F)) K Y ∧
    Y ≤ g.volume h P ∧ (a.price hh).admissible (g.bill F) Y ∧
    g.bill a.actual ≤ 2*u*g.volume h P + haltWeight*g.bill F + k*Y +
      quoteSlack*k*g.volume h P := g.general_high a.record hh a.path hf

end HighRun

/-- Uniform high alternative (H1) from actual growth and a finite menu.
The existential finite implementation may scan exponentially many subsets. -/
theorem high_from_input (hg : g.possible) (es : List E) (hall : ∀ e, e ∈ es)
    (P : Finset E) :
    ∃ a : g.HighRun P (g.ordinary es P),
      g.completes P a.actual ∧ g.bill a.actual ≤ 2*g.ordinaryY es P ∧
      ∀ F, g.completes P F →
        ∃ K Y, g.Groups P (g.ordinary es P) a.names a.prizes (realIds V (P ∪ F)) K Y ∧
         Y ≤ g.ordinaryY es P ∧
         (a.price (g.ordinary_spec hg es hall P)).admissible (g.bill F) Y ∧
         g.bill a.actual ≤ 2*u*g.ordinaryY es P + haltWeight*g.bill F + k*Y +
           quoteSlack*k*g.ordinaryY es P := by
  have hh := g.ordinary_spec hg es hall P
  obtain ⟨a⟩ := g.high_exists hh
  exact ⟨a,(a.feasible hh).1,(a.feasible hh).2,fun _ h => a.analysis hh h⟩

end
end R67.Net

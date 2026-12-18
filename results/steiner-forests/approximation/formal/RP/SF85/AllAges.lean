import RP.SF85.SlimPeriod
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)


theorem typed (hcap : v.capacity) (hk : kept g P F T J) : 0 ≤ v.entire J := by
  by_cases hn : ever g P F T J 2
  · by_cases hs : v.selected J
    · exact v.slim_duration hs hcap
    exact v.two_duration hk hn hs hcap
  exact v.three_duration hcap hk hn

theorem all_trees (hcap : v.capacity) (J : Finset V) :
    -2*ε*age g P F T J ≤ v.entire J := by
  by_cases hk : kept g P F T J
  · refine le_trans ?_ (v.typed hcap hk)
    linarith only [mul_nonneg eps_pos.le (age_nn g P F T J)]
  exact v.not_typed hk

theorem sponsor (hcap : v.capacity) (hl : tiny ≤ ε) :
    k*Y ≤ sumOver g T v.whole + 7*ε*g.bill F :=
  whole_history a.clock v.gift a.minimal a.history hl a.missed (v.all_trees hcap)

theorem receipts_due [Nonempty V] (w : Family a) (hcap : v.capacity) (hl : tiny ≤ ε) (hs : room cfg)
    (hpaid : sumOver g T v.whole ≤ sumOver g T (v.revenue v.rule (v.slots w v.rule)) +
      (4988*ε*g.bill F + 10*a.lost v.menu)) : Posts v :=
  v.earned w hs v.rule (by linarith only [hpaid,v.sponsor hcap hl])

end Board
end Scene
end Season
end Era
end
end R85

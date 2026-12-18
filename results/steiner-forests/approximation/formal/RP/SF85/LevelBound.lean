import RP.SF85.SweepTier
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

namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] 
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Sweep
open Tickets (Page)
variable [Nonempty V] [QCode D] {j₀ : ℕ}

theorem tier (hj : j₀ < visits)
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h) (hf : g.Minimal P F)
    (hp : (g.labels P h).Nonempty) {p : E → Mask D} (hr : g.Routing P F p)
    (hy : Y ≤ g.bill F) (hm : supports cfg) (hpay : Covered g P F h Y T cfg)
    (hs : Rates.pricesOK (g.counter P h hp) s₀)
    (hrj : Rejection g P h cfg d s₀ (g.counter P h hp).tol) :
    average (sheets g P h (indexAt j₀)) (fun z =>
      contribution g P F h T p s₀ (realList g P h j₀ d z)) ≤
      startPrice g P F h Y+10*(2*ε*g.bill F+slice g P h j₀) := by
  refine useful (sufficient (indexAt j₀)) ?_
  intro newrank hbase
  exact tier_at (tune:=newrank) (j₀:=j₀) hbase hj hc hh hf hp hr hy hm hpay hs hrj
end Scene
end Season
end Era
end
end R85

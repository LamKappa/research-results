import RP.SF85.LevelBound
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

theorem range_price (n : ℕ) (f : ℕ → ℚ) :
    average (List.range n) f = (∑ j ∈ range n, f j)/(n:ℚ) := by
  rw [average_on,List.length_range,← List.sum_toFinset f List.nodup_range,List.toFinset_range]

omit [DecidableEq D] [Fintype E] in
theorem bill_slices (hh : g.Progress P g.cost h) :
    average (List.range visits) (slice g P h) ≤ ε*g.volume h P := by
  rw [range_price,div_le_iff₀ (Nat.cast_pos.mpr Sweep.positive),mul_comm ε,
    mul_assoc,mul_comm ε,sweep_mass,mul_one]
  exact slices_disjoint hh

omit [DecidableEq D] [Fintype E] in
theorem total_cost (hh : g.Progress P g.cost h) (hy : g.volume h P ≤ g.bill F) (Y : ℚ)
    (f : ℕ → ℚ)
    (hf : ∀ j ∈ List.range visits,f j ≤
     startPrice g P F h Y+10*(2*ε*g.bill F+slice g P h j)) :
    average (List.range visits) f ≤ Net.burden (g.volume h P) (g.bill F) Y := by
  have hv : 0 < (List.range visits).length := by rw [List.length_range]; exact Sweep.positive
  have ht := average_mono hf
  rw [average_plus,average_flat hv,←average_mul,average_plus,average_flat hv] at ht
  have hs := (bill_slices hh).trans (mul_le_mul_of_nonneg_left hy eps_pos.le)
  unfold startPrice at ht
  unfold Net.burden
  linarith only [ht,hs,mul_nonneg eps_pos.le (g.bill_nn F)]

variable [Nonempty V] [QCode D]

theorem receipt (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hp : (g.labels P h).Nonempty) {p : E → Mask D}
    (hr : g.Routing P F p) (hy : Y ≤ g.bill F) (hm : supports cfg)
    (hpay : Covered g P F h Y T cfg) (hs : Rates.pricesOK (g.counter P h hp) s₀)
    (hrj : Rejection g P h cfg d s₀ (g.counter P h hp).tol) :
    across g P h d (contribution g P F h T p s₀) ≤ Net.burden (g.volume h P) (g.bill F) Y := by
  have hV := (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true F)
  unfold across
  apply total_cost hh hV Y
  intro j hj
  exact tier (List.mem_range.mp hj) hc hh hf hp hr hy hm hpay hs hrj
end Scene
end Season
end Era
end
end R85

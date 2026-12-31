import RP.SF165.Ledger.Implications

namespace R65.Ledger
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {b : Supply.ListOf D} {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}

open Supply (across)
variable [QCode D] [DecidableEq D]
variable (a₀ : Rate.Atlas)

/-- Prices of an actual public list, evaluated only on observed nonzero
signatures. The algorithm always evaluates the triangular posterior. -/
def respond (g : Net V E D) (P : Finset E) (h : History E) (b : Supply.ListOf D)
    (s : Mask D → ℚ) (i : Mask D) : ℚ :=
  if hi : i ∈ g.labels P h then
    let M := board g P h b s
    M.mix a₀ (M.reply a₀) ⟨i,hi⟩ (fun u => u.v)
  else 0

theorem respond_ok (hh : g.Progress P g.cost h) (hs : Supply.Stated g P h s) (hi : i ∈ g.labels P h) :
    0 ≤ respond a₀ g P h b s i ∧ respond a₀ g P h b s i ≤ Cfg.vmax := by
  rw [respond,dite_eq_left hi]
  exact Smooth.Market.bounded (valid hh hs b) a₀ ⟨i,hi⟩

theorem respond_cap (hh : g.Progress P g.cost h) (hs : Supply.Stated g P h s)
    (hi : i ∈ g.labels P h) (he : s i = Cfg.R) : respond a₀ g P h b s i = 0 := by
  rw [respond,dite_eq_left hi]
  exact Smooth.Market.zero (valid hh hs b) a₀ ⟨i,hi⟩ he

variable [Fintype E]
def level (g : Net V E D) (P : Finset E) (h : History E) (d : D)
    (s : Mask D → ℚ) (i : Mask D) :=
  across g P h d fun b => respond a₀ g P h b s i

theorem upper (hh : g.Progress P g.cost h) (d : D) {f : Supply.ListOf D → ℚ} {v : ℚ}
    (he : ∀ z : (Supply.spread hh d).Idx, f (Supply.contents hh d z) ≤ v) :
    across g P h d f ≤ v := by
  rw [← Supply.agrees hh d]
  exact Pricing.Panel.upper _ fun _ => he _

theorem lower (hh : g.Progress P g.cost h) (d : D) {f : Supply.ListOf D → ℚ} {v : ℚ}
    (he : ∀ z : (Supply.spread hh d).Idx, v ≤ f (Supply.contents hh d z)) :
    v ≤ across g P h d f := by
  rw [← Supply.agrees hh d]
  exact Pricing.Panel.lower _ fun _ => he _

theorem range_level (hh : g.Progress P g.cost h) (hs : Supply.Stated g P h s)
    (hi : i ∈ g.labels P h) (d : D) :
    0 ≤ level a₀ g P h d s i ∧ level a₀ g P h d s i ≤ Cfg.vmax :=
  ⟨lower hh d (fun _ => (respond_ok a₀ hh hs hi).1),
    upper hh d (fun _ => (respond_ok a₀ hh hs hi).2)⟩

theorem cap_level (hh : g.Progress P g.cost h) (hs : Supply.Stated g P h s)
    (hi : i ∈ g.labels P h) (d : D) (he : s i = Cfg.R) : level a₀ g P h d s i = 0 :=
  le_antisymm (upper hh d (fun _ => (respond_cap a₀ hh hs hi he).le))
    (range_level a₀ hh hs hi d).1

end
end R65.Ledger

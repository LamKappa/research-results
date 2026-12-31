import RP.SF165.App.Node

namespace R65.App
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {b : Supply.ListOf D} {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}

variable [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E]
variable {A : Rate.Atlas} {x : Exposure} {S : Finset E} {hp : (g.labels P h).Nonempty}
variable {k : ℕ}


def Stops (k : ℕ) : Prop :=
  ∀ {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V]
    [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
    [Nonempty V] [Nonempty D] (g : Net V E D) (P F : Finset E) (h : History E),
    g.free ⊆ P → ¬g.serves P → g.Progress P g.cost h →
    g.Minimal P F → ∀ Y T K b,
    Public.Scene g P F h (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) Y T K →
    Public.Allocation g P F (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) T b →
    Clock.Evidence (2*g.volume h P) (g.bill F) (g.bill (halt g P h k))
      (Public.Meter.read g P F T (Public.lastName g P h) b)

def Funds (A : Rate.Atlas) : Prop :=
  ∀ {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V]
    [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
    [Nonempty V] [Nonempty D] (g : Net V E D) (P F : Finset E) (h : History E),
    g.free ⊆ P → ¬g.serves P → ∀ hh : g.Progress P g.cost h, g.Minimal P F →
    ∀ (d : D) (hp : (g.labels P h).Nonempty) Y T K b,
    Public.Scene g P F h (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) Y T K →
    Public.Allocation g P F (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) T b →
    ∃ w, Ledger.Receipt A g P F h hp d (Public.Meter.read g P F T (Public.lastName g P h) b) w hh

theorem approved (hq : Stops k) (hd : Funds A) : Valid (algorithm A k) := by
  intro V E D _ _ _ _ _ _ _ _ _ g hg P hp
  by_cases he : g.serves P
  · change (offer A k g P).Good g P
    rw [offer,dite_eq_right (show ¬Request g P from fun hr => hr.2.2 he)]
    exact paid_idle he
  let r : Request g P := ⟨hg,hp,he⟩
  let _ : Nonempty D := (Public.nonempty he).1
  let _ : Nonempty V := (Public.nonempty he).2
  let h := ordinary g P
  have hh := step r
  obtain ⟨F,hf,ht⟩ := g.optimal_minimal hg P
  obtain ⟨Y,T,K,b,c,u,_⟩ := Public.compare_all hh hp hf.serves
  have hstop := hq g P F h hp he hh hf Y T K b c u
  obtain ⟨w,hw⟩ := hd g P F h hp he hh hf (index r) (required r) Y T K b c u
  change (offer A k g P).Good g P
  apply Offer.combine g P _ (feasible hg hp A k) (g.total_volume (primary hh).roster)
    ht (x:=Public.Meter.read g P F T (Public.lastName g P h) b)
  · rw [assigned r]
    exact hw.assembled hf _
  · rw [halts r]
    exact hstop

theorem reduced (hq : Stops k) (hd : Funds A) (ht : FastRule (algorithm A k)) : Target :=
  close Sale.M_pos (approved hq hd) ht

end
end R65.App

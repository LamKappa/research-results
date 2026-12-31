import RP.SF165.Ledger.Draw
import RP.SF165.Ledger.Coupon
import RP.SF165.Ledger.Compensation
import RP.SF165.App.Combine
import RP.SF167.Sizing

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

variable [Fintype E] [QCode V] [QCode E] [QCode D] [Nonempty V] [Nonempty D]
  {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
  {A : Rate.Atlas} {hp : (g.labels P h).Nonempty}

structure Round (a : Season.Scene g P F h Y T) (Z : Finset (TrialID V E))
    (b : Finset V → Stop.Crown V) (key : Mask D → D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (τ : ℚ) (z : Mask D → Rate.Action) where
  free : g.free ⊆ P
  active : ¬g.serves P
  place : Public.Scene g P F h (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) Y T Z
  share : Public.Allocation g P F (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) T b
  latest : Latest g P h key
  prices : Supply.Stated g P h s₀
  book : Sheet a L s₀ τ
  terms : Pays g P h L s₀ z

def returns (a : Season.Scene g P F h Y T) (key : Mask D → D) :=
  cash g P F T key (Rebate.extra g P F h T a.paths)

def release (a : Season.Scene g P F h Y T) (b : Finset V → Stop.Crown V) (L : Supply.ListOf D) :=
  feeCap (g.volume h P) (g.bill F) (Public.Meter.read g P F T (Public.lastName g P h) b) +
    missCost * Coverage.lost a L

def Earns : Prop :=
  ∀ {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V]
    [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
    [Nonempty V] [Nonempty D] [_tune : Season.Precision]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {a : Season.Scene g P F h Y T} {Z : Finset (TrialID V E)} {b : Finset V → Stop.Crown V}
    {key : Mask D → D} {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {z : Mask D → Rate.Action},Round a Z b key L s₀ τ z →
    (∑ i ∈ g.labels P h,Role.trueDebit a L s₀ (returns a key) i (z i)) ≤ release a b L

theorem settle (ha : Earns)
    (hf : g.free ⊆ P) (hn : ¬g.serves P)
    (c : Public.Scene g P F h (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) Y T Z)
    (u : Public.Allocation g P F (Public.seats g P h) (Public.award g P h) (Public.lastName g P h) T b)
    (hk : Latest g P h key) (hs : Supply.Stated g P h s₀) (B : Sheet a L s₀ τ) :
    Allows A g P h L s₀ (returns a key) (release a b L + 10*(Cfg.ε*g.bill F)) := by
  apply Role.allows a B.exposed B.grade hs
  intro w hw
  have hx := ha (z:=onBook A g P h L s₀ w) ⟨hf,hn,c,u,hk,hs,B,pays a.history hs A hw⟩
  rw [← sum_attach] at hx
  apply le_trans _ hx
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [entry]

end
end R65.Ledger

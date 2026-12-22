import RP.SF167.TrialScale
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


abbrev Scans (hr : g.Roster P h S p) :=
  ∀ n : ℕ, (g.scaled hr n).Scanner (g.menu P h p)

omit [Fintype E] in
theorem total_volume (hr : g.Roster P h S p) : 0 ≤ g.volume h P := by
  obtain ⟨h1,_,h2⟩ := g.prize_balance hr
  linarith only [h2,sum_nonneg (s:=univ) (fun v _ => h1 v)]

structure Stage (hr : g.Roster P h S p) (n : ℕ) where
  items : Finset (TrialID V E)
  rebates : V → ℚ
  clear : (g.scaled hr n).Cleared (g.menu P h p) (g.vMenu P h p) items p rebates (g.volume h P)
  cap : (g.scaled hr n).score items p ≤ 2*g.volume h P

def Advance (hr : g.Roster P h S p) (scan : g.Scans hr) (n : ℕ)
    (Z : Finset (TrialID V E)) (a : g.Stage hr n) :=
  (g.scaled hr n).score a.items p ≤ (g.scaled hr n).score Z p ∧
  ∃ H ⊆ Z, (g.scaled hr n).Stable H p ∧ (g.scaled hr n).score H p ≤ (g.scaled hr n).score Z p ∧
    ∃ m ≤ rounds V, (g.scaled hr n).Descent (g.menu P h p) (g.vMenu P h p)
      p (g.volume h P) (scan n) H a.items a.rebates m

theorem advance_exists (scan : g.Scans hr) (hz : Z ⊆ g.menu P h p)
    (hcap : (g.scaled hr n).score Z p ≤ 2*g.volume h P) :
    ∃ a, g.Advance hr scan n Z a := by
  obtain ⟨hn,_,hpay⟩ := g.prize_balance hr
  obtain ⟨T,d,ha,hb,hc⟩ := (g.scaled hr n).from_previous
    (g.total_volume hr) hn hpay (g.marked_menu hr n) (scan n) hz hcap
  exact ⟨⟨T,d,ha,hb.trans hcap⟩,hb,hc⟩

omit [Fintype E] in
theorem starting : (g.scaled hr 0).score ∅ p = 2*g.volume h P := by
  obtain ⟨hn,_,hpay⟩ := g.prize_balance hr
  rw [score,bill_empty,rent_empty _ _ hn,zero_add,hpay]

structure Stages (hr : g.Roster P h S p) (scan : g.Scans hr) where
  readout : ∀ n, g.Stage hr n
  start : g.Advance hr scan 0 ∅ (readout 0)
  next : ∀ n, g.Advance hr scan (n+1) (readout n).items (readout (n+1))

/-- Each prefix of the sequence is obtained by finite recursion. Only
entries 0 through 20138216 are used. -/
theorem stages_exist (scan : g.Scans hr) : Nonempty (g.Stages hr scan) := by
  obtain ⟨a,ha⟩ := g.advance_exists hr scan (empty_subset _) (g.starting hr).le
  have hb (n : ℕ) (b : g.Stage hr n) :
      ∃ c, g.Advance hr scan (n+1) b.items c :=
    g.advance_exists hr scan b.clear.actual ((g.scaled_next hr n _).trans b.cap)
  choose next hn using hb
  let f : ∀ n, g.Stage hr n := Nat.rec (motive:=g.Stage hr) a next
  exact ⟨⟨f,ha,fun n => hn n (f n)⟩⟩

/-- A fully instantiated finite scanner exists, with no implicit cost
comparison oracle. This witness uses all subsets. -/
def exactScans (hr : g.Roster P h S p) : g.Scans hr :=
  fun n => (g.scaled hr n).exhaustive _

end
end R67.Net

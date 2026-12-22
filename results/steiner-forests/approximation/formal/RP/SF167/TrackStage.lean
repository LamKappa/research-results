import RP.SF167.TrackLeaders
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [QCode V] [QCode E] [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open R67.Split ForestDP Band.Desk
namespace Track
variable {b' : V → ℚ} {t Y : ℚ} {N : Finset E}

variable [Fintype E] {h : History E} {Z : Finset (TrialID V E)}
  (hr : g.Roster P h S p) (scan : g.Scans hr) {n k : ℕ}


def fromLevel (hz : Z ⊆ g.menu P h p)
    (hcap : (g.scaled hr n).score Z p ≤ 2*g.volume h P) :
    {a : g.Stage hr n // g.Advance hr scan n Z a} :=
  let ht := g.prize_balance hr
  let r := g.scaled hr n
  let T := level r p (g.volume h P) (scan n) Z
  let d := price r T p
  have hc := level_ok r (g.total_volume hr) ht.1 ht.2.2 (g.marked_menu hr n) (scan n) hz hcap
  ⟨⟨T,d,hc.1,hc.2.1.trans hcap⟩,hc.2.1,hc.2.2⟩

def itinerary : ∀ n, g.Stage hr n
  | 0 => (fromLevel g hr scan (empty_subset _) (g.starting hr).le).1
  | n+1 =>
    let a := itinerary n
    (fromLevel g hr scan a.clear.actual ((g.scaled_next hr n _).trans a.cap)).1

def journey : g.Stages hr scan where
  readout := itinerary g hr scan
  start := by rw [itinerary]; exact (fromLevel g hr scan _ _).2
  next n := by
    rw [itinerary]
    exact (fromLevel g hr scan _ _).2

def high (h0 : Band.Enough Band.shifts k) (hp : g.Progress P g.cost h) : g.HighRun P h :=
  let roster := read_ok g hp
  let scans : g.Scans roster := fun i =>
    Band.Desk.scanner (g.scaled roster i) (g.menu P h (read g h P).2) h0
  ⟨_,_,roster,scans,journey g roster scans⟩

theorem high_ok (h0 : Band.Enough Band.shifts k) (hp : g.Progress P g.cost h) :
    Band.Recorded k (high g h0 hp) := fun _ => Band.Desk.verified _ _ h0

/-- Equality to the explicit formula is retained without asking the kernel to
evaluate a closed numeral with billions of bits at this point. -/
private theorem symbolic (s : ℕ) :
    ∃ w : ℕ, Band.Enough s w ∧ w = 60000000000000000 * 60000000000000000 ^ (2*s+1) := by
  refine ⟨_,⟨Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),?_⟩,rfl⟩
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Band.gap,le_refl]

def width : ℕ := (symbolic Band.shifts).choose
theorem wide : Band.Enough Band.shifts width :=
  (symbolic Band.shifts).choose_spec.1
theorem width_formula :
    width = 60000000000000000 * 60000000000000000 ^ (2*Band.shifts+1) :=
  (symbolic Band.shifts).choose_spec.2

def upper (hp : g.Progress P g.cost h) := high g wide hp

theorem levels_ok (hp : g.Progress P g.cost h) :
    let a := upper g hp
    Band.Recorded width a ∧
    g.completes P a.actual ∧ g.bill a.actual ≤ 2*g.volume h P ∧
    ∀ F, g.completes P F →
      ∃ K Y, g.Groups P h a.names a.prizes (realIds V (P ∪ F)) K Y ∧
      Y ≤ g.volume h P ∧ (a.price hp).admissible (g.bill F) Y ∧
      g.bill a.actual ≤ 2*R67.u*g.volume h P + haltWeight*g.bill F + R67.k*Y +
        quoteSlack*R67.k*g.volume h P :=
  ⟨high_ok g wide hp,((upper g hp).feasible hp).1,((upper g hp).feasible hp).2,
    fun _ h => (upper g hp).analysis hp h⟩
end Track
end
end R67.Net

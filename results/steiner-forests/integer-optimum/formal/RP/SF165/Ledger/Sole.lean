import RP.SF165.Ledger.Phase
import RP.SF165.Supply.Notice
import RP.SF165.Supply.Timed
import RP.SF165.Rate.Early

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

open R67.Era.Season.Scene.Brief (realUse one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
open Supply.Pins (span span_time span_one fullDues wallet later live)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}
    {N : Registers a} {f n : Occ V E → ℚ} {R : Finset D}


def budget (a : Season.Scene g P F h Y T) (R : Finset D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (τ : ℚ) (z : Mask D → Rate.Action) (J : Finset V) :=
  wallet a J R s₀ L τ (activeTime a z J) - later a J R s₀ L

def advance (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (J : Finset V) :=
  (∑ i ∈ g.labels P h,passive a z J i*g.publicTime P h i) + total (book g T) (specialPay a z J)

def ticket (a : Season.Scene g P F h Y T) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (i : Mask D) :=
  Rate.S (s₀ i) (z i).toBody * singleTime g F T i +
    Rate.H (s₀ i) (z i).toBody * nonSingle g F T i +
    Rate.C * more g F T i + total (timesOf g T i) (credit a z)

def dormant (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  ∑ i ∈ a.pureWords J, if i ∉ L.enabled then g.publicTime P h i else 0

def tolerance (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  (1000000*Cfg.ε+100*Cfg.σ)*Era.load g P F T J + 100*dormant a L J

def ledgerVal (a : Season.Scene g P F h Y T) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action)
    (f : Occ V E → ℚ) (J : Finset V) (i : Mask D) :=
  total (timesOf g T i) f + activeTime a z J*(s₀ i*g.publicTime P h i) - ticket a s₀ z i

/-- What a single owner must show. The amounts are inclusive of the
adjustment when there are two positions. A row with no known exposure
does not require a new position payment here. -/
structure Sole (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (τ : ℚ) (z : Mask D → Rate.Action)
    (J : Finset V) (f : Occ V E → ℚ) : Prop where
  positive : ∀ r ∈ T,∀ U ∈ g.active r.old, owners g P F (word g U)={J} → 0 ≤ f ⟨r,U⟩
  low : ∀ r ∈ T,∀ U ∈ g.active r.old, owners g P F (word g U)={J} →
    Rebate.Hold g P F h T J → Era.count g P F r J=2 → Cfg.a+adj a z J ≤ f ⟨r,U⟩
  pure : ∀ r ∈ T,∀ U ∈ g.active r.old, owners g P F (word g U)={J} →
    ¬Rebate.Hold g P F h T J → a.known (word g U) → Rate.pureBase ≤ f ⟨r,U⟩
  follows : ∀ r ∈ T,∀ U ∈ g.active r.old, owners g P F (word g U)={J} →
    senior g P F h T r J → a.normal r U →
    (∃ d,finalMask g P F T J d≠0 ∧ word g U d≠0) → (Cfg.a+adj a z J)/4 ≤ f ⟨r,U⟩
  face : ∀ r ∈ T,senior g P F h T r J → ∀ A ⊆ g.active r.old,
    (∀ U ∈ A,a.normal r U ∧ owners g P F (word g U)={J}) →
    Rebate.Short g A (finalMask g P F T J) →
      Cfg.a+adj a z J ≤ ∑ U ∈ A,f ⟨r,U⟩
  charge : (∑ i ∈ exclusive g P F h J,total (timesOf g T i) f) +
      (∑ i ∈ a.pureWords J,(activeTime a z J*(s₀ i*g.publicTime P h i)-ticket a s₀ z i)) +
      advance a z J ≤
    budget a R L s₀ τ z J + adj a z J*(2*age g P F T J) + tolerance a L J

end
end R65.Ledger

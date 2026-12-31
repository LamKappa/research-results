import RP.SF165.Ledger.Charges
import RP.SF165.Ledger.Voice
import RP.SF165.Ledger.Shores
import RP.SF165.Ledger.Schedulers
import RP.SF165.Ledger.Reach
import RP.SF165.Rate.Tracks

/-! Statements of the position requirements. The signed adjustment at
two positions is charged before checking a net price. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

open R67.Era.Season
variable [prec : Season.Precision] {a : Season.Scene g P F h Y T}
    {i j : Mask D} {o : Occ V E}


def senior (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (r : Era V E) (J : Finset V) :=
  2 < Era.count g P F r J ∧ Rebate.Hold g P F h T J

def closePair (g : Net V E D) (P F : Finset E) (r : Era V E)
    (adj : Finset V → ℚ) (J : Finset V) := if Era.count g P F r J=2 then adj J else 0

def nearDue (g : Net V E D) (P F : Finset E) (adj : Finset V → ℚ) (o : Occ V E) :=
  ∑ J ∈ owners g P F (letter g o),closePair g P F o.1 adj J

def netDue (g : Net V E D) (P F : Finset E)
    (adj : Finset V → ℚ) (f : Occ V E → ℚ) (o : Occ V E) :=
  f o-nearDue g P F adj o

def heavy (g : Net V E D) (P F : Finset E) (r : Era V E) (U : Finset V) :=
  1 < (owners g P F (word g U)).card ∧
    (3 ≤ (owners g P F (word g U)).card ∨
    ∀ J ∈ owners g P F (word g U),Era.count g P F r J=2)

def tax (a : Season.Scene g P F h Y T) (p : Finset V → D) (o : Occ V E) (J : Finset V) :=
  if Rebate.Hold g P F h T J then
    if Era.count g P F o.1 J=2 ∧ direct g P F o.1 o.2=J then Cfg.doc else 0
  else if Era.count g P F o.1 J ≤ a.cap J ∧ letter g o (p J)≠0 then Cfg.due else 0

/-- Local requirements for the same prices, routing and payable adjustment. -/
structure Seats (a : Season.Scene g P F h Y T) (p : Finset V → D)
    (adj : Finset V → ℚ) (n : Occ V E → ℚ) : Prop where
  follow : Rails.Last g P F T p
  off : ∀ J,¬Rebate.Hold g P F h T J → adj J=0
  ceil : ∀ J,adj J ≤ Cfg.K
  erratic : ∀ r ∈ T,∀ U ∈ g.active r.old,¬a.normal r U →
    (∑ J ∈ owners g P F (word g U),tax a p ⟨r,U⟩ J) ≤ n ⟨r,U⟩
  ordinary : ∀ r ∈ T,∀ U ∈ g.active r.old,a.normal r U →
    (∀ J ∈ owners g P F (word g U),¬senior g P F h T r J) →
    Cfg.a*2/3 ≤ n ⟨r,U⟩ ∧ (1 < (owners g P F (word g U)).card → Cfg.φ ≤ n ⟨r,U⟩) ∧
    (heavy g P F r U → Cfg.a ≤ n ⟨r,U⟩)
  solitary : ∀ r ∈ T,∀ U ∈ g.active r.old,a.normal r U →
    ∀ J,owners g P F (word g U)={J} → Era.count g P F r J=2 →
      Rebate.Hold g P F h T J → Cfg.a ≤ n ⟨r,U⟩
  joined : ∀ r ∈ T,∀ U ∈ g.active r.old,a.normal r U →
    ∀ J ∈ owners g P F (word g U),senior g P F h T r J →
    (if owners g P F (word g U)={J} then
      (if ∃ d,finalMask g P F T J d≠0 ∧ word g U d≠0 then (Cfg.a+adj J)/4 else 0)
      else Rate.spend (adj J)) ≤ n ⟨r,U⟩
  parcel : ∀ r ∈ T,∀ J,senior g P F h T r J →
    ∀ A ⊆ g.active r.old,(∀ U ∈ A,a.normal r U ∧ owners g P F (word g U)={J}) →
      Rebate.Short g A (finalMask g P F T J) →
      Cfg.a+adj J ≤ ∑ U ∈ A,n ⟨r,U⟩

end
end R65.Ledger

import RP.SF165.Ledger.Charter
import RP.SF165.Ledger.Fair
import RP.SF165.Ledger.High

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

variable {g₀ : Finset V → Occ V E → ℚ}

open Supply.Period (limitPrice vacant vacant_cost vacant_timely vacant_fee)
open Supply.Pins (timelyOnly Held)

open R67.Era.Season.Scene.Brief (normalWeight ordinary_cap otherBasic normal_nn)

open R67.Guard (clip clip_eq)
open Supply.Pins.Measurement (uses core)
variable {B : Finset (Mask D)} {H : Mask D}

variable {c : Card D} {sp ask : Finset (Mask D)} {o' : Occ V E}


def earns (g : Net V E D) (P : Finset E) (h : History E) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) (i : Mask D) : Bool :=
  (z i).toSignal.eligible (kind g P h s₀ i)

def sponsors (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) (J : Finset V) :=
  (otherBasic a J).filter fun i => Rebate.Support g P F h T J i ∧ i ∈ L.enabled ∧
    earns g P h s₀ z i=true

def unitShadow (c : Card D) (A : Rate.Plan) (H x : Mask D) :=
  A.U*idleBit H x + A.ell*c.light x + A.z*c.dark x

def shadow (a : Season.Scene g P F h Y T) (R : Finset D) (z : Mask D → Rate.Action)
    (J : Finset V) (c : Card D) (e : E) :=
  unitShadow c (stage a z J) (clip R (finalMask g P F T J)) (clip R (a.paths e))

def ash (a : Season.Scene g P F h Y T) (R : Finset D) (z : Mask D → Rate.Action)
    (J : Finset V) (c : Card D) (o : Occ V E) :=
  savedAt g P F J (shadow a R z J c) o

def wide (g : Net V E D) (F : Finset E) (o : Occ V E) : ℚ := if 2 < Era.weight g F o then 1 else 0
def multiple (g : Net V E D) (F : Finset E) (o : Occ V E) : ℚ :=
  if Era.weight g F o = 1 then 0 else 1

def raw (a : Season.Scene g P F h Y T) (R : Finset D) (z : Mask D → Rate.Action)
    (J : Finset V) (c : Card D) (o : Occ V E) :=
  let A := stage a z J
  ash a R z J c o + credit a z o + (leftover A-A.rest)*wide g F o + Cfg.σ

def luck (a : Season.Scene g P F h Y T) (R : Finset D) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) (J : Finset V) (c : Card D) (o : Occ V E) :=
  let A := stage a z J
  let x := clip R (letter g o)
  raw a R z J c o - (A.U+A.ell)*(1+multiple g F o)/2 +
    if c.inside x then 0 else A.z*c.row x*s₀ (letter g o)

/-- The graph is only needed when one of the physical upgrades is used.
In non-upgrade mode we set all rows inside and both physical tariffs to zero. -/
def simple (c : Card D) := (∀ i,c.inside i) ∧ (∀ i,c.light i=0) ∧
    (∀ i,c.dark i=0) ∧ (∀ i,c.row i=0) ∧ (∀ i,¬c.wall i)

def Diagram (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V)
    (ask : Finset (Mask D)) (c : Card D) :=
  ((stage a z J).plain ∧ simple c) ∨
  (¬(stage a z J).plain ∧ a.edgeLabel (finalMask g P F T J) ∧
    Charter F a.paths R (clip R (finalMask g P F T J)) (sponsors a L s₀ z J) ask c)

structure Firing (a : Season.Scene g P F h Y T) (R : Finset D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D) : Prop where
  special_bound : ∀ o ∈ book g T,special a J o →
    ((stage a z J).U+(stage a z J).ell)/2 ≤ ash a R z J c o
  head : ∀ o ∈ timesOf g T (finalMask g P F T J),
    let A := stage a z J
    (A.U+A.ell+A.z)*multiple g F o ≤ raw a R z J c o
  positive : ∀ i ∈ otherBasic a J, ∀ o ∈ timesOf g T i,
    0 ≤ luck a R s₀ z J c o
  outer : ∀ i ∈ otherBasic a J,¬c.inside (clip R i) → ∀ o ∈ timesOf g T i,
    let A := stage a z J
    A.rho ≤ luck a R s₀ z J c o ∧
    (Era.weight g F o ≠ 1 → Rate.psi (s₀ i) A ≤ luck a R s₀ z J c o)
  single : ∀ i ∈ otherBasic a J,¬c.inside (clip R i) → ∀ o ∈ timesOf g T i,
    Era.weight g F o = 1 →
    let A := stage a z J
    let x := clip R i
    A.ell*(c.light x-1/2)+A.z*c.dark x+A.z*c.row x*s₀ i ≤ luck a R s₀ z J c o
  across : ∀ i ∈ otherBasic a J,∀ j ∈ otherBasic a J,
    i+j=finalMask g P F T J → ¬c.inside (clip R i) → ¬c.inside (clip R j) →
    ∀ o ∈ timesOf g T i,∀ o' ∈ timesOf g T j,
      Era.weight g F o=1 → Era.weight g F o'≠1 →
      let A := stage a z J
      Rate.ds (s₀ i) A + A.rho ≤ luck a R s₀ z J c o + luck a R s₀ z J c o'

end
end R65.Ledger

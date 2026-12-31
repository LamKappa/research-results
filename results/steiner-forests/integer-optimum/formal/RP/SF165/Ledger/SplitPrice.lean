import RP.SF165.Ledger.Trader
import RP.SF165.Ledger.CleanNames

/-! One price for every occurrence, fixed before selecting either side.
A debit is transferred only if BOTH complementary rows exist in the
basic list. Their actual directness is tested on the unprojected paths. -/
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

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
open Supply.Bias (faithful_basic)
variable {A : Finset (Finset V)}


def normalAsk (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (J : Finset V) (c : Card D) (i : Mask D) :=
  i ∈ otherBasic a J ∧ ¬ exceptions g P F h T L J i ∧ ¬ c.inside (clip R i) ∧
    a.edgeLabel i ∧ kind g P h s₀ i ≠ .capOrd

def openBill (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (J : Finset V) (c : Card D) (i : Mask D) :=
  i ∈ otherBasic a J ∧ ¬ exceptions g P F h T L J i ∧ ¬ c.inside (clip R i) ∧
    ¬ a.edgeLabel i

def routeB (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (J : Finset V) (c : Card D) (i : Mask D) :=
  normalAsk a R L s₀ J c i ∧ openBill a R L J c (partner g P F T J i)

/-- Full-row transfer to a physically absent complement. -/
def reverseB (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (J : Finset V) (c : Card D) (i : Mask D) :=
  routeB a R L s₀ J c (partner g P F T J i)

def stipend (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D)
    (i : Mask D) (single : Prop) :=
  let A := stage a z J
  let u := earns g P h s₀ z i
  if ¬a.edgeLabel i then
    A.half+A.J+(if reverseB a R L s₀ J c i then A.lam else 0)-A.rho
  else if kind g P h s₀ i = .capOrd then
    A.half+A.L+(if single then 0 else A.z/2-A.rho)
  else if routeB a R L s₀ J c i then
    (if single then Rate.B1 (s₀ i) u A else Rate.B2 u A)-A.rho
  else (if single then Rate.E1 (s₀ i) u A else Rate.E2 u A)-A.rho

def offerAt (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D)
    (i : Mask D) (o : Occ V E) :=
  if i = finalMask g P F T J then finalRate a z J
  else if exceptions g P F h T L J i then 2
  else if cheap g P F T o.1 J i then 0
  else if c.inside (clip R i) then (stage a z J).half
  else stipend a R L s₀ z J c i (Era.weight g F o=1) + luck a R s₀ z J c o

def amount (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D)
    (o : Occ V E) := offerAt a R L s₀ z J c (letter g o) o

structure Instant (a : Season.Scene g P F h Y T) (R : Finset D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action)
    (J : Finset V) (c : Card D) : Prop where
  nn : ∀ o ∈ book g T,letter g o ∈ a.pureWords J → 0 ≤ amount a R L s₀ z J c o
  marked : ∀ r ∈ T,∀ U ∈ g.active r.old,word g U ∈ a.pureWords J →
    senior g P F h T r J → a.normal r U →
    (∃ d,finalMask g P F T J d≠0 ∧ word g U d≠0) →
      finalRate a z J/4 ≤ amount a R L s₀ z J c ⟨r,U⟩
  covered : ∀ r ∈ T,senior g P F h T r J → ∀ A ⊆ g.active r.old,
    (∀ U ∈ A,a.normal r U ∧ owners g P F (word g U)={J}) →
    Rebate.Short g A (finalMask g P F T J) →
      finalRate a z J ≤ ∑ U ∈ A,amount a R L s₀ z J c ⟨r,U⟩

end
end R65.Ledger

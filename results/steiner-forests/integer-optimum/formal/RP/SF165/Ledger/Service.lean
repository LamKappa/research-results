import RP.SF165.Ledger.Binding
import RP.SF165.Ledger.Limits
import RP.SF165.Ledger.SeatMap
import RP.SF165.Rate.Permission
import RP.SF167.MixedLedger

/-! Row-by-row accounting for one feasible action. All credits that occur
in both the purchase bound and the demand bound are defined here. -/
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

open R67.Era.Season.Scene.Brief (realUse θ switchable withinOwners mixed waiting)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}

def stage (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (J : Finset V) :=
  let i := finalMask g P F T J
  if Rebate.Hold g P F h T J then (z i).plan (realUse a i) else offPlan

def adj (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (J : Finset V) :=
  (stage a z J).c * θ g P F h T J
def activeTime (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (J : Finset V) :=
  (stage a z J).x + (stage a z J).y

def largest (g : Net V E D) (P F : Finset E) (e : Finset V → ℚ) (i : Mask D) :=
  (insert 0 ((owners g P F i).image e)).max' ⟨_,mem_insert_self ..⟩

def reroute (a : Season.Scene g P F h Y T) (s₀ : Mask D → ℚ) (i : Mask D) :=
  if switchable a i then max 0 (s₀ i - Cfg.R*Pricing.fraction g P h i) else 0

def anchor (a : Season.Scene g P F h Y T) (Q : Partition V)
    (s₀ : Mask D → ℚ) (e : Finset V → ℚ) (i : Mask D) :=
  (if i ∈ withinOwners a a.baseGroups then (1-Cfg.b3-largest g P F e i)*s₀ i else 0) +
  (if i ∈ withinOwners a Q then Cfg.b3*s₀ i else 0) + (1-Cfg.o)*reroute a s₀ i

def weightFee (n : ℕ) : ℚ := Cfg.w+((n:ℚ)-2)*Rate.C

def credit (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (o : Occ V E) :=
  ∑ i ∈ g.labels P h,if i ∈ Rebate.pool g P F h T a.paths o then
      Cfg.r*(z i).v*Rebate.cut g P F h T a.paths o else 0

def background (a : Season.Scene g P F h Y T) (key : Mask D → D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (Q : Partition V) (i : Mask D) :=
  total (timesOf g T i) (fun o => weightFee (weight g F o)) +
   Cfg.r*(z i).v*flatRate g P F T key i +
   (anchor a Q s₀ (activeTime a z) i - s₀ i*(z i).v - Role.truePrice a L i (z i))*g.publicTime P h i

def passive (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (J : Finset V) (i : Mask D) :=
  if mixed g P F i ∧ J ∈ owners g P F i ∧ timely g P F T a.cap J i then (stage a z J).x else 0

def special (a : Season.Scene g P F h Y T) (J : Finset V) (o : Occ V E) :=
  mixed g P F (letter g o) ∧ J ∈ owners g P F (letter g o) ∧ a.known (letter g o) ∧
    senior g P F h T o.1 J ∧ weight g F o=2 ∧
    g.isolate P F J (letter g o) ≠ finalMask g P F T J

def saved (A : Rate.Plan) := (A.y-A.z+A.U+A.ell)/4

def specialPay (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (J : Finset V) (o : Occ V E) :=
  if special a J o then saved (stage a z J) else 0

def support (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (J : Finset V)
    (i : Mask D) :=
  (1-(z i).hazard)*total (timesOf g T i) (waiting a J) +
  passive a z J i*g.publicTime P h i + total (timesOf g T i) (specialPay a z J)

def income (a : Season.Scene g P F h Y T) (key : Mask D → D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (Q : Partition V) (i : Mask D) :=
  background a key L s₀ z Q i + total (timesOf g T i) (credit a z) + ∑ J,support a z J i

/-- The mixed rows are submitted inclusive of their own receipts.
A net charge still has to be turned into the actual payment with nearDue. -/
structure Multi (a : Season.Scene g P F h Y T) (key : Mask D → D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (Q : Partition V)
    (p : Finset V → D) (f : Occ V E → ℚ) : Prop where
  erratic : ∀ r ∈ T,∀ U ∈ g.active r.old,mixed g P F (word g U) → ¬a.normal r U →
    (∑ J ∈ owners g P F (word g U),tax a p ⟨r,U⟩ J) ≤ netDue g P F (adj a z) f ⟨r,U⟩
  ordinary : ∀ r ∈ T,∀ U ∈ g.active r.old,mixed g P F (word g U) → a.normal r U →
    (∀ J ∈ owners g P F (word g U),¬senior g P F h T r J) →
    Cfg.φ ≤ netDue g P F (adj a z) f ⟨r,U⟩ ∧
    (heavy g P F r U → Cfg.a ≤ netDue g P F (adj a z) f ⟨r,U⟩)
  joined : ∀ r ∈ T,∀ U ∈ g.active r.old,mixed g P F (word g U) → a.normal r U →
    ∀ J ∈ owners g P F (word g U),senior g P F h T r J →
    Rate.spend (adj a z J) ≤ netDue g P F (adj a z) f ⟨r,U⟩
  total_cost :
    (∑ i ∈ g.labels P h,if mixed g P F i then total (timesOf g T i) f else 0) ≤
      (∑ i ∈ g.labels P h,if mixed g P F i then income a key L s₀ z Q i else 0) +
      (100000*Cfg.ε+40*Cfg.σ)*g.bill F

end
end R65.Ledger

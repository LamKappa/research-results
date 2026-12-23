import Candidate.TickCharges
import Candidate.ChooseTicket
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

abbrev Rule := Rat × Bool × Bool × Bool

def indexed (m : Dock V) (x : V) :=
  universe4.find? (fun i => decide (x∈m.idsOf i))

def trialRule (m : Dock V) (x : V) (k : Index) : Action→Rule
  | .direct => (0,false,false,true)
  | .child i b =>
      (if x∈Batch.ids (side (bag m.groups i) b) then 1 else 0,false,false,true)
  | .bulk f q => (q k,f && decide (0<q k ∧ q k<1),false,true)
  | .keep _ sel q => (q k,false,false,sel k)
  | .mix _ _ n i q f =>
      (if k=i then q else if k.val<n then 0 else 1,decide (k=i) && f,false,inner n k)
  | .measured i q => (if k=i then q else 0,false,decide (k=i),true)
  | .front _ i _ q f => (if k=i then q else 0,decide (k=i) && f,decide (k=i) && !f,true)

def instruction (m : Dock V) (a : Action) (x : V) :=
  ((m.indexed x).map (fun i => m.trialRule x i a)).getD ((0,false,false,false):Rule)

def premium (L base previous fee : Rat) (b : Rule) :=
  if b.2.1 then b.1*(base/2+previous)+(1-b.1)*(3/2*base-L+fee)
  else Refill.rate b.1*previous

def lineCharge (m : Dock V) (r : V→Rat) (b : Rule) (x : V) : Lot :=
  let price := if b.2.2.1 then m.realized r x else m.tariff.old x
  let L := m.groups.residual x
  (L,b.1,premium L (m.groups.mu x) price (m.tariff.reserve x) b,b.2.2.2)

def amounts (m : Dock V) (r : V→Rat) (a : Action) (x : V) :=
  m.lineCharge r (m.instruction a x) x

def sampleTime (m : Dock V) (r : V→Rat) (b : Rule) (x : V) :=
  if b.2.2.1 then sample m.d m.pool x (m.rings x) r m.time (m.reading x) else m.time

def codeOf (q : Rat) := (40*q).floor.toNat

def booking (m : Dock V) (r : V→Rat) (b : Rule) (x : V) :=
  if b.2.1 && decide (0<b.1 ∧ b.1<1) then some (m.paidArc r x (codeOf b.1)).2 else none

def outing (m : Dock V) (r : V→Rat) (b : Rule) (x : V) :=
  advertised m.d m.pool x (m.rings x) r (m.sampleTime r b x) b.1
    (m.lineCharge r b x).loss (m.booking r b x)

def prepay (m : Dock V) (r : V→Rat) (a : Action) (x : V) :=
  m.outing r (m.instruction a x) x

end OnlineRTSP.Advance.Dock


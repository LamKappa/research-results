import Candidate.BridgeClock
import Candidate.SpareTrigger
import Candidate.LongEnding
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}
variable {served selected pre own P Q post pure delayed : List V} {tag : V→Bool}
    {trial : V→List V × List V} {mark : V→Rat} {stamp : V→Rat} {i j : V} {J : Nat}
variable {need : V→List V}
variable {route : Type} {init : Launch} {offer : Proposal route} {delay : Rat}
    {W0 : Route.Series V} {pivot : V} {tasks : V→Task V} {routeIn : List V}

variable {arm : Test} {target : List V} {look quote : V→Rat}
    {g : Enclose.Book} {ledger : List (V×Rat)}
    {visits : List (Listing.Station V)} {options : Geo.Alternates V} {tr : Listing.Trip V}

def supportedDelay (d : Space V) (pool : List V) (se : List (Geo.Ball V)) (t : Geo.Stage V)
    (o : V) (r : V→Rat) (time : Rat) (done : List V) (pairs : V→List V)
    (init : Launch) (offer : Proposal route) (delay : Rat) (entry : Entry) : Prop :=
  ∀ w, entry=.front w →
    0<free init offer delay ∧ ∃ X stamp val, Geo.Samples d pool se t o r time done pairs X stamp val ∧
      w=usedDelay (HeadRule.status init offer delay) (sumOn X val)

theorem supportedDelay.window (supp : supportedDelay d pool se t o r time done pairs init offer delay
    arm.entry)
    (h : Geo.Geometry d pool o se s t (2*Geo.sparseFactor J)) (full : ∀ x,x∈pool)
    (stock : Geo.Outstanding d pool se t o done pairs) (timed : Geo.Dated d r pool o C ledger)
    (onset : time=Geo.trigger init) (nn : 0≤time) (start : time+d.d o j≤B)
    (upper : init.length≤init.x-init.y) (first : delay≤baseGap init.x C+100*slackCost C)
    (u : PaidTrip d pool parts r o visits j B false R 0 tr K)
    (m : Geo.LocatedList d pool se t o parts visits)
    (shape : HeadRule.lengthTerms d o init offer options)
    (coverage : Geo.FullOptions o (Geo.wanted pool o (luggage visits tr.2.2)) options) :
    0≤addTime arm.entry ∧ ∀ w, arm.entry=.front w →
      w≤totalGap init.x C-delay+init.x+Deterministic.extra init offer-
        via d o o (Geo.lastPrice d pool o visits tr J options) := by
  have cap := HeadRule.shortcut_test m h full shape coverage
  have lo (w : Rat) (e : arm.entry=.front w) :
      0≤w ∧ w≤totalGap init.x C-delay+init.x+Deterministic.extra init offer-
          via d o o (Geo.lastPrice d pool o visits tr J options) := by
    obtain ⟨a,X,f,v,b,z⟩ := supp w e
    rw [z]
    exact Geo.safe_extension cap upper onset timed.nonneg first
      (fun p => b.earliest h full stock timed u m start nn p options) a
  constructor
  · cases e : arm.entry
    · exact (lo _ e).1
    · exact Rat.le_refl
  · exact fun w e => (lo w e).2

theorem verified_tail (f : Enclose.ClosedBook g) (strict : ∀ x y,d.d x y=0→x=y)
    (h : Geo.Geometry d pool o se s t (2*Geo.sparseFactor J)) (full : ∀ x,x∈pool)
    (m : Geo.LocatedList d pool se t o parts visits)
    (timed : Geo.Dated d r pool o C ledger)
    (stock : Geo.Outstanding d pool se t o done pairs)
    (finished : ∀ x∈done,r x≤time) (onset : time=Geo.trigger init)
    (nn : 0≤time) (start : time+d.d o j≤H)
    (leg : d.d o j≤HeadRule.rearAmount offer L arm.entry)
    (lower : 1+init.x≤staticAllowance*C)
    (upper : init.length≤init.x-init.y) (first : delay≤baseGap init.x C+100*slackCost C)
    (near : Geo.Near d (Geo.activePoints d pool se t o done) o routeIn)
    (program : Route.Routing (Geo.activePoints d pool se t o done) (Geo.remotes d pool se t o r time) o pivot W0)
    (live : Geo.Explicit W0 pool (Geo.project d se t o) done r time)
    (shape : HeadRule.lengthTerms d o init offer (Geo.heldRoutes routeIn pivot W0))
    (supp : supportedDelay d pool se t o r time done pairs init offer delay arm.entry)
    (ex : 0≤S)
    (arrival : HeadRule.leftBudget init offer delay L arm.entry≤H+B)
    (finish : H+driveLength d j o visits+B≤1+init.x+delay+addTime arm.entry+S)
    (pay : HeadRule.Debits (HeadRule.status init offer delay) arm head (sizeOfList visits)
      (lead visits) B (S+leakage d parts visits+risk (HeadRule.quota (sizeOfList visits) B))
        (smallError C (Geo.diamSum d pool se t))) :
    Geo.FinalCost d o j r visits H
      (HeadRule.completeRun g d pool r o visits j H B head J (Geo.heldRoutes routeIn pivot W0))
      (219/100*C) := by
  have u := HeadRule.on_route f strict m.ok r o j H B head
  have high : time+d.d o j ≤ H+HeadRule.pad (sizeOfList visits) B := by
    unfold HeadRule.pad;grind
  have hp : 0≤H := by have := d.pos o j;grind
  have covered := Geo.return_supported u m (Rat.le_trans (show time≤time+d.d o j by
    have := d.pos o j;grind) high) h full near finished program live
  have w := supportedDelay.window (arm:=arm) supp h full stock timed onset nn high upper first
    u m shape covered
  have ds := h.diameter_control timed
  rw [show Geo.tiny=1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel] at ds
  exact HeadRule.through_pass f strict m h full timed leg hp lower (by grind) first shape
    w.1 ex arrival finish pay covered w.2

end OnlineRTSP.Advance


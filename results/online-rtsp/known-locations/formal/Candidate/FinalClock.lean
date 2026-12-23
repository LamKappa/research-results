import Candidate.ThreeReturns
import Candidate.TravelClosing
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {a0 : Listing.Station V} {out : Listing.Output V} {parts : V → List V}
    {stops : List (Listing.Station V)} {tr : Listing.Trip V} {flat : Bool}
    {vs : List V} {R H W T U : Rat} {P : V → Prop} {rem : List V} {ask : Rat → Rat} {total : Rat}

variable {J : Nat} {opt : Alternates V}
def lastPrice (d : Space V) (pool : List V) (o : V) (stops : List (Listing.Station V))
    (tr : Listing.Trip V) (J : Nat) (opt : Alternates V) :=
  bestExit d o (wanted pool o (luggage stops tr.2.2)) opt J

def lastOrder (d : Space V) (pool : List V) (o : V) (stops : List (Listing.Station V))
    (tr : Listing.Trip V) (J : Nat) (opt : Alternates V) :=
  unpack (ordered (luggage stops tr.2.2) (o::lastPrice d pool o stops tr J opt))

def completeTrip (d : Space V) (pool : List V) (o : V) (r : V → Rat)
    (stops : List (Listing.Station V)) (tr : Listing.Trip V) (J : Nat) (opt : Alternates V) :=
  let end0 := Drive.finishAt d r o o tr.1 (lastOrder d pool o stops tr J opt)
  (end0.1,tr.2.1++end0.2)

structure FinalCost {V : Type} (d : Space V) (o u : V) (r : V → Rat)
    (stops : List (Listing.Station V)) (time : Rat) (a : Rat × Drive.Script V) (cap : Rat) : Prop where
  closes : Drive.Runs d r u time a.2 o a.1
  serves : (Drive.done a.2).Perm (stops.flatMap requirements)
  paid : a.1 ≤ cap

theorem LocatedList.last {tr : Listing.Trip V} (data : LocatedList d pool se t o parts stops)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (full : ∀ x,x∈pool)
    (leg : d.d o u ≤ L) :
    let line := lastPrice d pool o stops tr J opt
    HomeLine d pool o u (wanted pool o (luggage stops tr.2.2)) line L := by
  obtain ⟨a,b,c⟩ := data.last_set h full tr
  exact ⟨a,b,(best_choice h a b c opt).1,leg⟩

theorem LocatedList.tight {tr : Listing.Trip V}
    (data : LocatedList d pool se t o parts stops)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (full : ∀ x,x∈pool)
    (all : FullOptions o (wanted pool o (luggage stops tr.2.2)) opt) :
    via d o o (lastPrice d pool o stops tr J opt) ≤ lengthCap d o opt := by
  obtain ⟨a,b,c⟩ := data.last_set h full tr
  exact option_upper h a b c all

theorem LocatedList.actual_tail (data : LocatedList d pool se t o parts stops)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (full : ∀ x,x∈pool)
    (clock : Geo.Dated d r pool o C p)
    (run : PaidTrip d pool parts r o stops u time flat B H tr total) :
    FinalCost d o u r stops time (completeTrip d pool o r stops tr J opt)
      (max tr.1 C+via d o o (lastPrice d pool o stops tr J opt)+rings d stops tr.2.2) := by
  have dst := (data.last (tr:=tr) (opt:=opt) h full (show d.d o u≤d.d o u from Rat.le_refl))
  have ⟨e,v⟩ := dst.delivers full
  have ⟨x,k⟩ := unload (d0:=d) run.count.symm
  rw [x] at e
  rw [k] at v
  let q := lastOrder d pool o stops tr J opt
  let l := Drive.finishAt d r o o tr.1 q
  have ⟨a,b⟩ := run.visits
  refine ⟨a.thenRun (Drive.end_runs ..),?_,?_⟩
  · change (Drive.done (tr.2.1++l.2)).Perm _
    rw [Drive.done_append,show Drive.done l.2=q from Drive.visited_end ..]
    exact (e.append_left _).trans b
  · have g : l.1 ≤ max tr.1 C + via d o o q :=
      Drive.end_limit d o o tr.1 (fun x _ => clock.released full x)
    change via d o o q ≤ via d o o (lastPrice d pool o stops tr J opt)+rings d stops tr.2.2 at v
    change l.1 ≤ _
    grind

theorem LocatedList.real_bound (data : LocatedList d pool se t o parts stops)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (full : ∀ x,x∈pool)
    (clock : Geo.Dated d r pool o C p)
    (run : Executes d pool parts r o stops u time false B 0 tr)
    (leg : d.d o u ≤ L) (nn : 0≤time) (b0 : 0≤B) :
    let line := lastPrice d pool o stops tr J opt
    let cash := sizeOfList stops-Listing.target (sizeOfList stops) B 0 (lead stops)
    let Z := excessLimit d o line L C (time+B)
    FinalCost d o u r stops time (completeTrip d pool o r stops tr J opt)
      (max (time+driveLength d u o stops+B) C+via d o o line+
        (cash+Z+risk B+leakage d parts stops)) := by
  have cap := (h.ledger full clock (data.last (tr:=tr) (opt:=opt) h full leg) data run
    (data.to_home run) nn b0).2
  have c := data.actual_tail (opt:=opt) h full clock run
  have x := c.paid;have w := run.returns
  exact ⟨c.closes,c.serves,by grind⟩

end OnlineRTSP.Geo

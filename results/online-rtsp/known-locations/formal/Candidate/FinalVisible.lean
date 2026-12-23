import Candidate.FinalClock
import Candidate.RouteKnowledge
namespace OnlineRTSP.Geo
open Network Listing
open Enclose
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {a0 : Listing.Station V} {out : Listing.Output V} {parts : V → List V}
    {stops : List (Listing.Station V)} {tr : Listing.Trip V} {flat : Bool}
    {vs : List V} {R H W T U : Rat} {P : V → Prop} {rem : List V}

variable {J : Nat} {g : Book} {r' : V → Rat} {now : Rat}

def finishing (g : Book) (d : Space V) (pool : List V) (o : V) (r : V → Rat)
    (stops : List (Listing.Station V)) (J : Nat) (opt : Alternates V) (x : V) (time : Rat) (flat : Bool) (b H : Rat) :=
  completeTrip d pool o r stops (walk g d pool r o stops x time flat b H) J opt

theorem finishing_known (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (data : Admissible pool parts stops) (cash : Listing.Feasible stops B H)
    (o x : V) (time : Rat) (flat : Bool) (J : Nat) (opt : Alternates V) :
    Drive.Online (fun r => (finishing g d pool o r stops J opt x time flat B H).2) := by
  intro r r' n seen
  have a := trip_known f strict data cash o x time flat seen
  let v := walk g d pool r o stops x time flat B H
  let z := walk g d pool r' o stops x time flat B H
  dsimp only [finishing,completeTrip]
  by_cases k : v.1 ≤ n
  · have e : v=z := a.2 k
    unfold v z at e
    rw [e]
    exact Drive.through_attach _ (Drive.end_known d o o z.1 (lastOrder d pool o stops z J opt) r r' n seen)
  · have h0 : n<z.1 := by
      by_cases j : z.1≤n
      · have eq : z=v := (trip_known f strict data cash o x time flat seen.reverse).2 j
        rw [eq] at j;contradiction
      · grind
    have w (π : V → Rat) (u : Listing.Trip V) (e : n<u.1) :=
      (Drive.end_runs d π o o u.1 (lastOrder d pool o stops u J opt)).future e
    exact (Drive.through_ignore _ _ (w r v (by grind))).trans
      (a.1.trans (Drive.through_ignore _ _ (w r' z h0)).symm)

theorem finishing_actual (opt : Alternates V) (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (data : LocatedList d pool se t o parts stops)
    (h : Geometry d pool o se s t (2*sparseFactor J))
    (full : ∀ y,y∈pool) (cash : Listing.Feasible stops B 0)
    (clock : Geo.Dated d r pool o C p)
    (leg : d.d o u ≤ L) (nn : 0≤time) :
    let tr := walk g d pool r o stops u time false B 0
    let line := lastPrice d pool o stops tr J opt
    let cost := sizeOfList stops-Listing.target (sizeOfList stops) B 0 (lead stops)
    let Z := excessLimit d o line L C (time+B)
    FinalCost d o u r stops time (finishing g d pool o r stops J opt u time false B 0)
      (max (time+driveLength d u o stops+B) C+via d o o line+
       (cost+Z+risk B+leakage d parts stops)) :=
  data.real_bound h full clock (execution f strict data.ok cash r o u time false) leg nn cash.1

end OnlineRTSP.Geo

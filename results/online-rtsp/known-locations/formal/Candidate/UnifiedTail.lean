import Candidate.PrimeCausal
import Candidate.ChosenClock
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}
variable {job : Listing.Station Y0} {g0 : Enclose.Book} {l : List (Listing.Station Y0)}
    {parts : Y0 → List Y0} {x0 home : Y0} {tr : Listing.Trip Y0}

variable {se : List (Geo.Ball Y0)} {s t : Geo.Stage Y0} {J : Nat}
    {options : Geo.Alternates Y0} {clock : List (Y0×Rat)}

def completeRun (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (o : Y0) (l : List (Listing.Station Y0)) (x : Y0) (time B : Rat) (enhance : Bool)
    (J : Nat) (opt : Geo.Alternates Y0) :=
  Geo.completeTrip d pool o π l (process g d pool π o l x time B enhance) J opt

theorem process_seen (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (m : Admissible pool parts l) (same : Drive.See π σ now)
    (o x : Y0) (time B : Rat) (enhance : Bool) :
    SameTrip now (process g0 d0 pool π o l x time B enhance)
       (process g0 d0 pool σ o l x time B enhance) := by
  have fit := cap_time m B
  cases enhance
  · exact trip_known f strict m (compatible m fit) o x _ false same
  · exact visible_boost f strict m fit o x _ same

theorem final_release (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (m : Admissible pool parts l) (o x : Y0) (time B : Rat) (enhance : Bool)
    (J : Nat) (opt : Geo.Alternates Y0) :
    Drive.Online (fun π => (completeRun g0 d0 pool π o l x time B enhance J opt).2) := by
  intro r r' n seen
  have a := process_seen f strict m seen o x time B enhance
  let v := process g0 d0 pool r o l x time B enhance
  let z := process g0 d0 pool r' o l x time B enhance
  dsimp only [completeRun,Geo.completeTrip]
  by_cases k : v.1≤n
  · have e : v=z := a.2 k
    unfold v z at e;rw [e]
    exact Drive.through_attach _
      (Drive.end_known d0 o o z.1 (Geo.lastOrder d0 pool o l z J opt) r r' n seen)
  · have h0 : n<z.1 := by
      by_cases j : z.1≤n
      · have eq : z=v := (process_seen f strict m seen.reverse o x time B enhance).2 j
        rw [eq] at j;contradiction
      · grind
    have w (π : Y0 → Rat) (u : Listing.Trip Y0) (e : n<u.1) :=
      (Drive.end_runs d0 π o o u.1 (Geo.lastOrder d0 pool o l u J opt)).future e
    exact (Drive.through_ignore _ _ (w r v (by grind))).trans
      (a.1.trans (Drive.through_ignore _ _ (w r' z h0)).symm)

theorem client_flow (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (m : Admissible pool parts l) (π : Y0→Rat) (o x : Y0) (time B : Rat) (enhance : Bool)
    (J : Nat) (opt : Geo.Alternates Y0) :
    let z := completeRun g0 d0 pool π o l x time B enhance J opt
    Drive.Runs d0 π x time z.2 o z.1 := by
  have a := on_route f strict m π o x time B enhance
  have delay : time≤time+pad (sizeOfList l) B := by unfold pad;grind
  exact (a.visits.1.starts delay).thenRun (Drive.end_runs ..)

theorem bill_inequality {B P C N H A F D Y U X G S : Rat}
    (wait : P+H=max 0 B)
    (end0 : A+P+D+H≤F)
    (total : F-(A+P+D+H)+Y≤N-G+U)
    (revenue : max 0 B-X≤G)
    (complete : S≤max F C+R+Y) :
    S≤max (A+D+B) C+R+(N-B+X+U) := by grind

def footprint (d : Space Y0) (o x : Y0) (time B : Rat) (stops : List (Listing.Station Y0))
    (C S Z U : Rat) (enhance : Bool) :=
  max (time+driveLength d x o stops+B) C + S +
    (sizeOfList stops-B+priceBound enhance stops B+Z+
     risk (quota (sizeOfList stops) B)+U)

theorem funded {x Z r p u a : Rat} (h : x-p-r≤u) (k : u≤a+Z) : x-(p+Z+r)≤a := by grind

theorem move_start {time b c K H S : Rat} (q : c+H=max 0 b)
    (a : K-(time+b)≤S) : K-(time+H+c)≤S := by grind

theorem shift_allowance {time b c K H S T R : Rat} (q : c+H=max 0 b)
    (a : K-(time+b)+R≤S+T) : K-(time+H+c)+R≤S+T := by grind

set_option maxHeartbeats 750000 in
theorem faithful (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (m : Geo.LocatedList d0 pool se t o parts l)
    (h : Geo.Geometry d0 pool o se s t (2*Geo.sparseFactor J)) (full : ∀ x,x∈pool)
    (timed : Geo.Dated d0 π pool o C clock) (leg : d0.d o x0 ≤ L) (nn : 0≤time)
    (enhance : Bool) (B : Rat) (opt : Geo.Alternates Y0) (nz : 0≤Z)
    (cap : C-(time+B)+8*Geo.tau*C ≤
      Geo.backCost L (via d0 o o (Geo.lastPrice d0 pool o l
        (process g0 d0 pool π o l x0 time B enhance) J opt))+Z) :
    let tr := process g0 d0 pool π o l x0 time B enhance
    let S := via d0 o o (Geo.lastPrice d0 pool o l tr J opt)
    Geo.FinalCost d0 o x0 π l time (completeRun g0 d0 pool π o l x0 time B enhance J opt)
      (footprint d0 o x0 time B l C S Z (leakage d0 parts l) enhance) := by
  let z := process g0 d0 pool π o l x0 time B enhance
  let S := via d0 o o (Geo.lastPrice d0 pool o l z J opt)
  have u := on_route f strict m.ok π o x0 time B enhance
  have comfort := quota_sum m.ok.total B
  have e := m.last (tr:=z) (opt:=opt) h full leg
  have pos : 0≤time+pad (sizeOfList l) B := by unfold pad;grind
  have enough : C-(time+pad (sizeOfList l) B + quota (sizeOfList l) B)+8*Geo.tau*C≤
      Geo.backCost L S+Z := shift_allowance comfort cap
  have common := h.shared full timed e m u (m.to_home u) pos nz enough
  have pay := u.earned_total common nz (from_zero common u.clocks (cap_time m.ok B).1 nz)
  have work := from_bill m.ok enhance B
  have last := m.actual_tail (opt:=opt) h full timed u
  refine ⟨client_flow f strict m.ok π o x0 time B enhance J opt,last.serves,?_⟩
  have credit : max 0 B-(priceBound enhance l B+Z+risk (quota (sizeOfList l) B))≤
      rewards z.2.2 := funded work pay
  have swapped : pad (sizeOfList l) B+quota (sizeOfList l) B=max 0 B :=
    (Rat.add_comm ..).trans comfort
  have cap0 := bill_inequality swapped u.returns u.tally credit last.paid
  unfold footprint completeRun
  simpa only [Rat.add_assoc] using cap0

end OnlineRTSP.HeadRule


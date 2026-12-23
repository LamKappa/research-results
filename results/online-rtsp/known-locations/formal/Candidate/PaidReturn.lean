import Candidate.AppendWork
import Candidate.InitialOrders
namespace OnlineRTSP.Bit
open Stack Network Geo Controller
variable {I A : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {d : ∀ i, Data (n i)} {r : ∀ i, Calendar (n i)} {k u : I → Rat} {J : Nat}

variable {e : I → Seed 0} {p : Controller.Plan 0}
def AfterCode (J : Nat) (p : Controller.Plan 0) : Prop :=
  ∀ {I : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {r : ∀ i, Calendar (n i)} (e : I → Seed 0), ViewMap N s m →
    Apply N s (fun i => Geo.reveal (r i)) → Ready N s (fun i => (e i).val) →
    (∀ i, OnlineRTSP.Valid (r i)) → (∀ i, UnitInput (m i) J) →
    (∀ i, (m i).routeCost≤45/100) → (∀ i,(m i).ready J (r i)=false) →
    Calc N s (fun i => (p (m i) (e i) (r i)).2)

theorem FirstController (a : AfterCode J p) :
    PricedCode J (firstRound J p) (fun t => t≤45/100) := by
  intro I N n s m r e h dates coin valid v small
  have t := h.first v small dates
  have test : Ready N s (fun i => (m i).ready J (r i)) := t.ready
  have first : Calc N s (fun i => ((m i).outward J (r i)).2.1) := t.trip.1.snd.fst
  have tail : Calc N s (fun i => (LaterResult J p (m i) (e i) (r i)).2) := by
    apply Calc.byCase test
    · let L := {i // (m i).ready J (r i)=false}
      let f : L → I := Subtype.val
      have z := a (r:=fun j => r (f j)) (fun j => e (f j)) (h.reindex f)
        (dates.pull f (PT.id (h.line.input.reindex f))) (coin.reindex f)
        (fun j => valid _) (fun j => v _) (fun j => small _) (fun j => j.property)
      exact z.same (fun j => by simp only [LaterResult,j.property,Bool.false_eq_true,ite_false];rfl)
    · let L := {i // (m i).ready J (r i)=true}
      let f : L → I := Subtype.val
      have end0 : Calc N s (fun i => ((m i).finalRide J (r i)).2) := t.close.snd
      exact (end0.pre f).same (fun j => by simp [LaterResult,j.property,f])
  exact first.append tail

theorem from_second (h : ∀ {n} (m : MapData n), UnitInput m J →
    m.routeCost≤45/100 → ReturnRule J p m)
    (a : AfterCode J p) (big : 77*epochs≤J) {g : Enclose.Book} (f : Enclose.ClosedBook g) :
    DeterministicTheorem :=
  Controller.deterministic_reduction (fun m v k => (h m v k).done v k) (FirstController a) big f

end OnlineRTSP.Bit


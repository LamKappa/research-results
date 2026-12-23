import Candidate.CascadeCost
import Candidate.AdjustedRing
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}

variable {offset : Rat} {m : Nat}

theorem recorded_cost (d : Space V) (pool : List V) (o : V) (r : V → Rat)
    (q budget : Rat) (left : List V) (m : Nat) (time B offset : Rat) :
    let u := sequence d pool o q r m left time B offset
    let atEnd := nextSize B q m
    pastPrice q u.2-2*q*sections u.2 budget =
      2*(B-atEnd)+2*q*m*(budget-offset-B) := by
  induction m generalizing left time B offset with
  | zero =>
    simp only [sequence,next_zero,Rat.natCast_ofNat]
    change 0-2*q*0=_;grind
  | succ m ih =>
    let z := round d pool o left q B r time
    let b := (1-q)*B
    let k := offset+q*B
    let y := sequence d pool o q r m z.2.2 z.1 b k
    have v : pastPrice q y.2-2*q*sections y.2 budget =
        2*(b-nextSize b q m)+2*q*m*(budget-k-b) := ih z.2.2 z.1 b k
    dsimp only [sequence]
    rw [next_succ,Rat.natCast_add,Rat.natCast_ofNat]
    change 2*q*quote d pool o left r time+pastPrice q y.2-
      2*q*((offset+quote d pool o left r time-budget)+sections y.2 budget)=
        2*(B-nextSize b q m)+2*q*(m+1)*(budget-offset-B)
    have eq : budget-k-b=budget-offset-B := by unfold k b;grind
    rw [eq] at v
    have e : b=B-q*B := by unfold b;grind
    grind

def staged (d : Space V) (pool : List V) (o : V) (q e0 : Rat) (m : Nat)
    (B : Rat) (left : List V) (r : V → Rat) (time : Rat) : Tour V :=
  let W := quote d pool o left r time
  let z := ratioStart ((1-e0)^m) q (min W B/B)
  let a := round d pool o left z B r time
  let g := sequence d pool o e0 r m a.2.2 a.1 (following z B W) (z*B)
  ((g.1.1,a.2.1++g.1.2.1,g.1.2.2),g.2)

def blended (z e0 B W : Rat) (l : List Check) := 2*z*min W B+pastPrice e0 l

structure Scheduled (d : Space V) (pool vs : List V) (o : V) (left : List V)
    (r : V → Rat) (q e0 B time : Rat) (m : Nat) (g : Tour V) : Prop where
  legal : Closed d o left r time g.1
  deadline : time+q*B ≤ g.1.1
  sample : OnDates d pool o left r time 0 g.1.1 g.2
  reads : g.2.length=m
  expense :
    let W := quote d pool o left r time
    let z := ratioStart ((1-e0)^m) q (min W B/B)
    g.1.1-(time+q*B)+via d o o g.1.2.2 ≤ B-q*B+blended z e0 B W g.2+
      4*((m:Rat)+1)*Geo.diameter d vs+3*gap (via d o o left) B
  charged :
    let W := quote d pool o left r time
    let z := ratioStart ((1-e0)^m) q (min W B/B)
    blended z e0 B W g.2-2*e0*sections g.2 (q*B)=
      2*z*min W B+2*(q-z)*B-2*e0*m*((1-q)*B+2*z*min W B)

end OnlineRTSP.Refill

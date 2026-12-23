import Candidate.LeaveCheck
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}

variable {H M t : Rat} {flag : Bool} {v : Tour V}


def power (a : Rat) := (1-a/64)^32
def chargeLine (q a t w : Rat) :=
  if a=0 then rate q*w else upperLoss (power a) a q t w
def reportCost (B W q a : Rat) (l : List Check) :=
  if a=0 then rate q*min W B else
    blended (ratioStart (power a) q (min W B/B)) (a/64) B W l

def depart (d : Space V) (pool : List V) (o : V) (left : List V)
    (q a B : Rat) (r : V → Rat) (time : Rat) : Tour V :=
  if a=0 then (perform d o time (q*B) (fixedPlan d pool o left (cheaper q) q r time),[])
  else staged d pool o q (a/64) 32 B left r time

def run (d : Space V) (pool : List V) (o : V) (left : List V)
    (q a B : Rat) (r : V → Rat) (time : Rat) :=
  rollOut d o r (depart d pool o left q a B r time)

structure OfferOK (B q a M t : Rat) : Prop where
  base : 0 < B
  before : 0 ≤ q
  maxQ : q ≤ 1
  later : 0 ≤ a
  available : a ≤ M
  total : M ≤ 1
  tangent : 0 ≤ t
  fits : a ≠ 0 → 1-power a ≤ q

structure Committed (d : Space V) (pool vs : List V) (o : V) (left : List V)
    (r : V → Rat) (time B q a M t : Rat) (v : Tour V) : Prop where
  executed : Closed d o left r time v.1
  duration : time+q*B ≤ v.1.1
  actual : OnDates d pool o left r time 0 v.1.1 v.2
  bound : let W := quote d pool o left r time
    v.1.1-(time+q*B)+via d o o v.1.2.2 ≤ B-q*B+reportCost B W q a v.2+
      132*Geo.diameter d vs+3*gap (via d o o left) B
  claim : ∀ H flag, let W := quote d pool o left r time
    reportCost B W q a v.2-M*keepCredit H (q*B) (min W B) v.2 ≤
      B*chargeLine q a t (min W B/B)-shareBefore M a flag*(H+min W B-q*B)

theorem direct_credit (k : OfferOK B q 0 M t) (W H : Rat) (flag : Bool) :
    reportCost B W q 0 []-M*keepCredit H (q*B) (min W B) [] ≤
      B*chargeLine q 0 t (min W B/B)-shareBefore M 0 flag*(H+min W B-q*B) := by
  have e := split_credit (e0:=0) (observed:=[]) (W:=min W B) (debit:=q*B)
    Rat.le_refl (by simp) k.available flag H
  have eq : B*(rate q*(min W B/B))=rate q*min W B := by
    rw [Rat.mul_comm B,Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt k.base)]
  simp only [chargeLine,reportCost,ite_true,eq]
  grind

theorem direct_commit (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q 0 M t)
    (r : V → Rat) (time : Rat) :
    Committed d pool vs o left r time B q 0 M t (depart d pool o left q 0 B r time) := by
  let y := fixedPlan d pool o left (cheaper q) q r time
  obtain ⟨p,u⟩ := leave_bound h d k.before k.maxQ B r time
  rw [depart,ite_eq_left rfl]
  refine ⟨play d o (q*B) p,?_,by simp [OnDates],?_,fun H f => direct_credit k _ H f⟩
  · dsimp only [perform,gap];grind
  · have w := travel_cost d o time (q*B) y
    have e := Geo.diameter_nonneg d vs
    dsimp only [reportCost,ite_true];rw [w]
    exact Rat.le_trans u (by grind)

theorem staged_commit (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (live : a≠0) (r : V → Rat) (time : Rat) :
    Committed d pool vs o left r time B q a M t (depart d pool o left q a B r time) := by
  have small : a ≤ 1 := Rat.le_trans k.available k.total
  have stage : 0 ≤ a/64 := by have := k.later;grind
  have lt : a/64 < 1 := by grind
  have work := schedule_ok (m:=32) h d k.base stage lt (k.fits live) k.maxQ r time
  rw [depart,ite_eq_right live]
  refine ⟨work.legal,work.deadline,work.sample,?_,?_⟩
  · have pay := work.expense
    rw [Rat.natCast_ofNat] at pay
    dsimp only [reportCost,power]
    rw [ite_eq_right live]
    exact Rat.le_trans pay (by grind)
  · intro H f
    have p := work.credit k.base stage lt (k.fits live) k.maxQ (h.measured d r time).1
      (show a=2*(a/64)*((32:Nat):Rat) by rw [Rat.natCast_ofNat];grind)
      k.available small t k.tangent f H
    dsimp only [reportCost,chargeLine]
    rw [ite_eq_right live,ite_eq_right live];exact p

end OnlineRTSP.Refill

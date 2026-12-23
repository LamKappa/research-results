import Candidate.HeadKnown
import Candidate.WorkStations
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

def demand (R b r : Rat) := R*goal (b/R) (r/R)-risk b
variable {job : Listing.Station Y0}

theorem cut_high (live : 0<R) (budget : p*R=b) (credit : X*R=w)
    (rate : goal p X≤guarantee 6 p 0 X) :
    demand R b w≤nextBill true R b 0 w := by
  have rp : b/R=p := by rw [←budget,Rat.mul_div_cancel (Rat.ne_of_gt live)]
  have rx : w/R=X := by rw [←credit,Rat.mul_div_cancel (Rat.ne_of_gt live)]
  have bound := Rat.mul_le_mul_of_nonneg_left rate (Rat.le_of_lt live)
  rw [demand,rp,rx,first_charge,Listing.amount,ite_eq_right (Rat.ne_of_gt live),ite_eq_left rfl,blanket,rp]
  rw [curve_six] at bound
  have price := congrArg (fun r => 2*p*r) budget
  have gross : R*(p-2*p*(p-0))=b-2*p*(b-0) := by grind
  rw [gross] at bound;grind

theorem ordinary (s : Current R b 0 w W) (rate : goal (b/R) (w/R)≤Listing.best (b/R) 0 (w/R)) :
    demand R b w≤nextBill false R b 0 w := by
  have h := s.context.pos
  have q := Rat.mul_le_mul_of_nonneg_left rate (Rat.le_of_lt h)
  rw [demand,nextBill,current_charge s hold_positive,target,
    show (0:Rat)/R=0 by rw [Rat.div_def,Rat.zero_mul],accrued_zero];grind

def advanced (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (a : Listing.Station Y0) (time R b : Rat) : Listing.Output Y0 :=
  let p := b/R
  let X := a.2.2.1/R
  if X≤1/20 then handle g d pool π a false time R b 0 else
  if 13/20≤X then handle g d pool π a (decide (p≤1/40)) time R b 0 else
    let z := decision d pool a.1 π R p X 193 0 0 a.2.1 time
    (settleArea d a.1 π a.2.2.2 z.1,z.2)

abbrev Met (d : Space Y0) (pool vs : List Y0) (π : Y0 → Rat) (a : Listing.Station Y0)
    (time R b : Rat) (out : Listing.Output Y0) :=
  StopWith d pool vs π a false time R b 0 out (fun _ => demand R b a.2.2.1)

theorem converted {mode : Bool} (h : StationFacts d0 pool vs π job mode time R b 0 out)
    (pos : 0<job.2.2.1) (k : demand R b job.2.2.1≤nextBill mode R b 0 job.2.2.1) :
    Met d0 pool vs π job time R b out := by
  refine ⟨h.run,h.clock,h.waited,h.durable,h.real,h.roomread,h.uses,?_,h.charge⟩
  intro v
  have u := h.pays v
  rw [topBasis,ite_eq_left pos] at u
  exact Rat.le_trans k u

end OnlineRTSP.HeadRule


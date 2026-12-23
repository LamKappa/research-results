import Candidate.HoldAgain
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

def budgetCount (n : Nat) (R b : Rat) :=
  2*(holdLimit-n) + (if pivot<b/R then 2 else 1)

def blanketVisit (d : Network.Space V) (pool : List V) (o : V) (π : V → Rat)
    (left : List V) (time R b H r : Rat) : Output V :=
  fixedOut R b r (Refill.quote d pool o left π time) time
    (Refill.follow d pool o left false (b/R) 0 r H π time)

def cutoffVisit (d : Network.Space V) (pool : List V) (o : V) (π : V → Rat)
    (left : List V) (time R b H r : Rat) : Output V :=
  cutOut R b r (Refill.follow d pool o left false 0 0 r H π time)

def chargeVisit (d : Network.Space V) (pool : List V) (o : V) (π : V → Rat)
    (left : List V) (time R b H r : Rat) (c : Code) : Output V :=
  sellOut c R b r (Refill.quote d pool o left π time) time
    (Refill.follow d pool o left false (part c R b r) c.a r H π time)

def attemptHold (d : Network.Space V) (pool : List V) (o : V) (π : V → Rat)
    (left : List V) (time R b H r : Rat) (c : Code) :=
  Refill.follow d pool o left true (part c R b r) 0 r H π time

def visitLoop (g : Book) (d : Network.Space V) (pool : List V) (o : V) (π : V → Rat) :
    Nat → Nat → Bool → List V → Rat → Rat → Rat → Rat → Rat → Output V
  | 0,_,flat,left,time,_,b,H,_ => ((time,[],left),flat,b,H,0,[])
  | k+1,n,flat,left,time,R,b,H,r =>
    if flat then blanketVisit d pool o π left time R b H r else
    if n=holdLimit then cutoffVisit d pool o π left time R b H r else
    let c := order g R b H r (Refill.quote d pool o left π time)
    if c.tag=1 then
      visitLoop g d pool o π k n (locked c.j) left (time+(b-pivot*R))
        R (pivot*R) (nextCredit b H R) r
    else if c.tag=4 then
      let z := attemptHold d pool o π left time R b H r c
      let q := part c R b r
      if z.2.1=r then spentAll b r q z else
        prepend z (visitLoop g d pool o π k (n+1) false z.1.1.2.2 z.1.1.1 (R-z.2.1)
          (b-q*r) 0 (r-z.2.1))
    else if 4<c.tag then chargeVisit d pool o π left time R b H r c
    else blanketVisit d pool o π left time R b H r

def allot (g : Book) (d : Network.Space V) (pool : List V) (o : V) (π : V → Rat)
    (flat : Bool) (left : List V) (time R b H r : Rat) :=
  visitLoop g d pool o π (2*holdLimit+2) 0 flat left time R b H r

theorem waiting_decreases (e : pivot < b/R) (u : 0 < R) (n : Nat) :
    budgetCount n R (pivot*R)<budgetCount n R b := by
  rw [budgetCount,budgetCount,pivot_div u,ite_eq_right (by grind),ite_eq_left e]
  omega

theorem hold_decreases (step : n<holdLimit) (R b A B : Rat) :
    budgetCount (n+1) A B<budgetCount n R b := by
  unfold budgetCount
  split <;> split <;> omega

theorem basic_offer (base : 0 < r) (lo : 0≤q) (hi : q≤1) : Refill.OfferOK r q 0 0 0 :=
  ⟨base,lo,hi,Rat.le_refl,Rat.le_refl,by decide +kernel,Rat.le_refl,fun e => False.elim (e rfl)⟩

theorem has_blanket (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time)) (n : Nat) :
    Served d pool vs o left π time true n R b H r
      (blanketVisit d pool o π left time R b H r) :=
  fixed_served cur n (Refill.payment state d (uniform_action cur) π time H false) rfl

theorem has_cut (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time)) :
    Served d pool vs o left π time false holdLimit R b H r
      (cutoffVisit d pool o π left time R b H r) :=
  cut_served cur (Refill.payment state d (basic_offer cur.valid Rat.le_refl (by decide +kernel)) π time H false)
    (fee_free ..)

end OnlineRTSP.Listing


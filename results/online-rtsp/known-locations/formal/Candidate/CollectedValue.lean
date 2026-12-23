import Candidate.CarriedTarget
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


def saleQuote (j : Nat) (p h X w q P a t : Rat) (flag : Bool) :=
  let m := slopeOf j P
  carryPrice j P (p-q*X) (1-X)+X*(q-Refill.chargeLine q a t w)+
    Refill.shareBefore m a flag*(h+X*(w-q))

theorem scaled_quote (s : Ratios R b H r W p h X w) (j : Nat) (q P a t : Rat) (flag : Bool) :
    R*saleQuote j p h X w q P a t flag =
      R*carryPrice j P (p-q*X) (1-X) +
      (q*r-r*Refill.chargeLine q a t w+
        Refill.shareBefore (slopeOf j P) a flag*(H+min W r-q*r)) := by
  let u := Refill.shareBefore (slopeOf j P) a flag
  let y := Refill.chargeLine q a t w
  have d : R*(h+X*(w-q))=H+min W r-q*r := by
    rw [Rat.mul_add,←Rat.mul_assoc,Rat.mul_comm R h,Rat.mul_comm R X,s.prev,s.fraction]
    have := s.cap;grind
  have e : R*(X*(q-y))=q*r-r*y := by
    rw [←Rat.mul_assoc,Rat.mul_comm R X,s.fraction];grind
  change R*(_+X*(q-y)+u*(h+X*(w-q)))=_+(_-r*y+u*(H+min W r-q*r))
  rw [Rat.mul_add,Rat.mul_add,e]
  rw [show R*(u*(h+X*(w-q)))=u*(R*(h+X*(w-q))) by grind,d];grind

theorem sell_paid (s : Ratios R b H r W p h X w)
    (mode : Permitted j P (p-q*X) (1-X))
    (pay : q*r-r*Refill.chargeLine q a t w+
        Refill.shareBefore (slopeOf j P) a flag*(H+min W r-q*r) ≤ S+slopeOf j P*K) :
    R*saleQuote j p h X w q P a t flag ≤ S+payment j (R-r) (b-q*r) K := by
  obtain ⟨u,v,c⟩ := delayed_ratios s q
  have room := Rat.mul_nonneg (show 0 ≤ 1-X by have := s.right;grind) (Rat.le_of_lt s.pos)
  have h0 := reserve_paid mode s.pos room K u v c
  rw [scaled_quote s];grind

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {z : Refill.Payment V} {π : V → Rat} {time : Rat}

theorem real_sale
    (bill : Refill.Recorded d pool vs o left π time r H q a (slopeOf j P) t false z)
    (due : W=Refill.quote d pool o left π time)
    (cur : Current R b H r W)
    (mode : Permitted j P (b/R-q*(r/R)) (1-r/R)) (flag : Bool) :
    R*saleQuote j (b/R) (H/R) (r/R) (splitPrice W r) q P a t flag ≤
      z.2.1+payment j (R-r) (b-q*r) z.2.2 := by
  apply sell_paid cur.context mode
  rw [due];exact bill.incentive rfl flag

theorem real_hold
    (bill : Refill.Recorded d pool vs o left π time r H q a M t true z)
    (due : W=Refill.quote d pool o left π time)
    (cur : Current R b H r W)
    (pos : 0 < q) (lim : q ≤ 1) (afford : q*(r/R) ≤ b/R)
    (test : afterLoss (b/R) (r/R) (q*(r/R)) ≤ initialLoss (b/R) (r/R) (q*(r/R))) :
    R*chordQuote (b/R) (r/R) q (splitPrice W r) ≤
      z.2.1+commitment 5 (R-z.2.1) (b-q*r) 0 (r-z.2.1) := by
  apply hold_paid cur pos lim afford test
  rw [due];exact (bill.retained rfl).1

end OnlineRTSP.Listing

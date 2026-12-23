import Candidate.LiveAmount
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}


theorem flat_or_empty (s : b=p*R) (c : 0 ≤ H) (p1 : p ≤ 1/2) (r : Rat) :
    amount true 0 R b H r=max (b-2*p*(b-H)) H := by
  rw [amount]
  split
  · rename_i e
    have l := Rat.mul_le_mul_of_nonneg_right p1 c
    have z : b=0 := by rw [s,e,Rat.mul_zero]
    rw [z];grind
  · rename_i e
    have k : b/R=p := by rw [s,Rat.mul_div_cancel e]
    rw [ite_eq_left rfl,blanket,k]

theorem blanket_exit (cur : Current R b H r W) (n : Nat)
    (debit : S=b/R*r) (cost : S-2*(b/R)*min W r ≤ G)
    (credit : 0≤K) (enough : H+min W r-S ≤ K) (u : Rat) :
    openBill true n R b H r ≤ G+nextBill true (R-r) (b-S) K u := by
  have s := cur.context
  have d := Rat.mul_nonneg s.slack (Rat.le_of_lt cur.valid)
  have x : 0 ≤ min W r := by have := cur.valid;have := cur.bills;grind
  have l := Rat.mul_le_mul_of_nonneg_right s.half x
  have w := Rat.mul_le_mul_of_nonneg_left enough s.slack
  have e : b-S=b/R*(R-r) := by have := s.weight;grind
  have v := accrued_positive (Rat.le_of_lt cur.valid) n
  rw [first_charge,flat_or_empty e credit s.half,openBill,amount,
    ite_eq_right (Rat.ne_of_gt s.pos),ite_eq_left rfl,blanket]
  unfold risk;grind

theorem uniform_action (cur : Current R b H r W) : Refill.OfferOK r (b/R) 0 0 0 :=
  ⟨cur.valid,cur.context.slack,by have := cur.context.half;grind,
    Rat.le_refl,Rat.le_refl,by decide +kernel,Rat.le_refl,fun e => False.elim (e rfl)⟩

theorem price_double (bound : p≤1/2) : Refill.rate p=2*p := by
  rw [Refill.rate];grind

theorem uniform_time (cur : Current R b H r W) :
    0≤b-b/R*r ∧ b-b/R*r ≤ (R-r)/2 := by
  have s := cur.context
  have nn : 0 ≤ R-r := by have := cur.active;grind
  have l := Rat.mul_nonneg s.slack nn
  have u := Rat.mul_le_mul_of_nonneg_right s.half nn
  have v := s.weight;grind

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {z : Refill.Payment V} {π : V → Rat} {time : Rat}

theorem real_uniform
    (bill : Refill.Recorded d pool vs o left π time r H (b/R) 0 0 0 false z)
    (due : W=Refill.quote d pool o left π time)
    (cur : Current R b H r W) (n : Nat) (u : Rat) :
    openBill true n R b H r ≤ z.2.1+nextBill true (R-r) (b-b/R*r) z.2.2 u := by
  apply blanket_exit cur n rfl _ bill.credit _ u
  · have a := bill.incentive rfl false
    simp only [Refill.chargeLine,Refill.shareBefore,ite_true,Bool.false_eq_true,ite_false,
      Rat.zero_mul,←due,price_double cur.context.half] at a
    have k := Rat.div_mul_cancel (a:=min W r) (Rat.ne_of_gt cur.valid)
    have := congrArg (fun x => b/R*x) k;grind
  · rw [bill.nextH rfl,←due]
    exact (Refill.top_credit ..).2.1

end OnlineRTSP.Listing


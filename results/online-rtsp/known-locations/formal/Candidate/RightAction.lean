import Candidate.RightCorner
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


theorem zero_loss (p : Rat) : loss 0 p 0=flat (row 0) p := by
  rw [loss,ite_eq_right (by decide : (0:Nat)≠5)];grind

theorem leave_zero (p h X w q P : Rat) :
    saleQuote 0 p h X w q P 0 0 true-guarantee 0 p h X =
      flat (row 0) p-(1-X)*flat (row 0) P-
      (1+122/100*P)*((p-q*X)-delayed (p-q*X) (1-X))+
      X*(122/100*P*(w-q)-Refill.rate q*w)+122/100*(P-p)*h := by
  rw [normal_zero]
  simp only [saleQuote,carryPrice,slopeOf,zero_loss,Refill.chargeLine,Refill.shareBefore,
    zero_price,show ¬ (0:Nat)=7 by decide,ite_false,ite_true]
  grind

theorem unit_formula (p h X w P : Rat)
    (basic : delayed (p-1*X) (1-X)=p-1*X) (eq : P*(1-X)=p-X) :
    saleQuote 0 p h X w 1 P 0 0 true-guarantee 0 p h X =
      flat (row 0) p-flat (row 0) P+
        X*(flat (row 0) P-122/100*P+(122/100*P-3/2)*w-122/100*(1-P)*h) := by
  rw [leave_zero,basic,show Refill.rate 1=3/2 by decide +kernel]
  have t := congrArg (fun y => h*y) eq;grind

theorem unit_wins (s : Corner p X) (price : w ≤ 63/100)
    (credit : h ≤ 18/100) (eq : P*(1-X)=p-X) :
    guarantee 0 p h X < saleQuote 0 p h X w 1 P 0 0 true := by
  obtain ⟨l,b,x,y⟩ := s
  have pos : 0 < 1-X := by grind
  have lo : 499/1000 ≤ P := Rat.le_of_mul_le_mul_right (by rw [eq];grind) pos
  have le : P ≤ p := by
    apply Rat.le_of_mul_le_mul_right _ pos
    have := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt x)
    rw [eq];grind
  have hi := Rat.le_trans le b
  have k := right_high lo hi
  have slope := (right_change lo le b).1
  have v := Rat.mul_le_mul_of_nonneg_left credit (show 0 ≤ 1-P by grind)
  have a := Rat.mul_le_mul_of_nonneg_left price (show 0 ≤ 3/2-122/100*P by grind)
  have t : 0 < 176/100*(1-P)+flat (row 0) P-122/100*P+
      (122/100*P-3/2)*w-122/100*(1-P)*h := by grind
  have q := Rat.mul_pos x t
  have g := unit_formula p h X w P (by unfold delayed;grind) eq
  grind

theorem skip_wins (s : Corner p X) (price : 63/100 ≤ w)
    (credit : 13/100 ≤ h) (eq : P*(1-X)=p) (room : p ≤ (1-X)/2) :
    guarantee 0 p h X < saleQuote 0 p h X w 0 P 0 0 true := by
  obtain ⟨l,b,x,y⟩ := s
  have pos : 0 < 1-X := by grind
  have lo : 499/1000 ≤ p := by grind
  have le : p ≤ P := by
    apply Rat.le_of_mul_le_mul_right _ pos
    have := Rat.mul_nonneg (show 0 ≤ p by grind) (Rat.le_of_lt x)
    rw [eq];grind
  have hi : P ≤ 1/2 := Rat.le_of_mul_le_mul_right (by rw [eq];grind) pos
  have k := right_high (Rat.le_trans lo le) hi
  have slope := (right_change lo le hi).2
  have v := Rat.mul_le_mul_of_nonneg_left credit (show 0 ≤ P by grind)
  have a := Rat.mul_le_mul_of_nonneg_left price (show 0 ≤ P by grind)
  have t : 0 < flat (row 0) P-177/100*P+122/100*P*(w+h) := by grind
  have q := Rat.mul_pos x t
  have g := leave_zero p h X w 0 P
  rw [show Refill.rate 0=0 by decide +kernel,
    show delayed (p-0*X) (1-X)=p by unfold delayed;grind] at g
  have r := congrArg (fun k => h*k) eq;grind
end OnlineRTSP.Listing

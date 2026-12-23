import Candidate.ForcedDeletion
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


def accrued (n : Nat) (r : Rat) := (n:Rat)*r/10000000000000

theorem accrued_positive (nn : 0 ≤ r) (n : Nat) : 0 ≤ accrued n r := by
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) nn
  unfold accrued;grind

theorem at_limit (r : Rat) : accrued holdLimit r=100*r := by
  have eq : (holdLimit:Rat)=1000000000000000 := by decide +kernel
  rw [accrued,eq];grind

theorem hold_reserve (n : Nat) (nn : 0 ≤ r) (k0 : 0 ≤ S) (step : 1/10000 ≤ q) (b : Rat) :
    risk (b-q*r)+accrued (n+1) (r-S) ≤ risk b+accrued n r := by
  have v := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) k0
  have h := Rat.mul_le_mul_of_nonneg_right step nn
  unfold risk accrued
  rw [Rat.natCast_add,Rat.natCast_ofNat];grind

theorem exit_reserve (n : Nat) (nn : 0 ≤ r) (step : 0 ≤ q) (b R : Rat) :
    risk (delayed (b-q*r) (R-r)) ≤ risk b+accrued n r := by
  have := accrued_positive nn n
  have := Rat.mul_nonneg step nn
  unfold risk delayed;grind

theorem forced_reserve (c : Current R b 0 r W) :
    commitment 5 R b 0 r-risk b-accrued holdLimit r ≤
      commitment 0 (R-r) (delayed b (R-r)) 0 0-risk (delayed b (R-r)) := by
  have := before_delete c
  have eq : delayed b (R-r) ≤ b := by unfold delayed;grind
  rw [at_limit];unfold risk;grind

def unpaid (i n : Nat) (R b H r : Rat) := commitment i R b H r-risk b-accrued n r

theorem paid_stay (cur : Current R b H r W) (step : 1/10000 ≤ q) (gain : 0 ≤ S) (n i : Nat)
    (quote : commitment i R b H r ≤ S+commitment 5 (R-S) (b-q*r) 0 (r-S)) :
    unpaid i n R b H r ≤ S+unpaid 5 (n+1) (R-S) (b-q*r) 0 (r-S) := by
  have := hold_reserve n (Rat.le_of_lt cur.valid) gain step b
  unfold unpaid;grind

theorem paid_sale (cur : Current R b H r W) (step : 0 ≤ q) (n i : Nat)
    (quote : commitment i R b H r ≤ S+payment j (R-r) (b-q*r) K) :
    unpaid i n R b H r ≤ S+(payment j (R-r) (b-q*r) K-risk (delayed (b-q*r) (R-r))) := by
  have := exit_reserve n (Rat.le_of_lt cur.valid) step b R
  unfold unpaid;grind

theorem stay_cost {c f f' D : Rat} (pos : 0 ≤ c) (bill : f'+c ≤ f+4*D) :
    c+3*f' ≤ 3*f+12*D := by grind

theorem group_cap {c f D : Rat} {n : Nat} (lim : n ≤ holdLimit) (nn : 0 ≤ D)
    (initial : c ≤ 3*f+(12*(n:Rat)+132)*D) :
    c ≤ 3*f+(20*(holdLimit:Rat)+200)*D := by
  have t := Rat.natCast_nonneg (a:=holdLimit)
  have v := Rat.natCast_le_natCast.mpr lim
  have := Rat.mul_le_mul_of_nonneg_right
    (show 12*(n:Rat)+132 ≤ 20*(holdLimit:Rat)+200 by grind) nn
  grind

end OnlineRTSP.Listing

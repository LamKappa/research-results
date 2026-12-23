import Candidate.CollectedValue
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


theorem basic_rate (x : Rat) :
    flat (row 0) x =
      (initial x + 1530984*sq (positive (x-325/1000)) -
        6892464*sq (positive (x-4/10)))/10000000 := by
  have a : (140:Rat)/1000=14/100 := by decide +kernel
  have b : (210:Rat)/1000=21/100 := by decide +kernel
  have c : (270:Rat)/1000=27/100 := by decide +kernel
  have d : (400:Rat)/1000=4/10 := by decide +kernel
  simp only [row,flat,value,fees,sumOn,List.foldr_cons,List.foldr_nil,initial,a,b,c,d,sq]
  grind

theorem agree (small : p ≤ 28/100) : flat (row 0) p=curve p :=
  (basic_rate _).trans (curve_original small).symm

theorem hinge_lip {x y t : Rat} (start : 0 ≤ t) (grow : x ≤ y) (hi : y ≤ 1/2) :
    0 ≤ sq (positive (y-t))-sq (positive (x-t)) ∧
      sq (positive (y-t))-sq (positive (x-t)) ≤ y-x := by
  let b := positive (y-t)
  let a := positive (x-t)
  have z : 0 ≤ b-a ∧ b-a ≤ y-x ∧ 0 ≤ b+a ∧ b+a ≤ 1 := by
    unfold b a positive;grind
  have := Rat.mul_nonneg z.1 z.2.2.1
  have := Rat.mul_le_mul_of_nonneg_left z.2.2.2 z.1
  change 0 ≤ sq b-sq a ∧ sq b-sq a ≤ y-x
  unfold sq;grind

theorem flat_lip {x y : Rat} (_lo : 0 ≤ x) (grow : x ≤ y) (hi : y ≤ 1/2) :
    flat (row 0) y-flat (row 0) x ≤ 3*(y-x) := by
  have a := hinge_lip (by decide +kernel : (0:Rat) ≤ 14/100) grow hi
  have b := hinge_lip (by decide +kernel : (0:Rat) ≤ 21/100) grow hi
  have c := hinge_lip (by decide +kernel : (0:Rat) ≤ 27/100) grow hi
  have d := hinge_lip (by decide +kernel : (0:Rat) ≤ 325/1000) grow hi
  have e := hinge_lip (by decide +kernel : (0:Rat) ≤ 4/10) grow hi
  have f : sq y-sq x ≤ y-x := by
    have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 1-y-x by grind)
    unfold sq;grind
  rw [basic_rate,basic_rate,initial,initial]
  grind

theorem bound_zero (lo : 0 ≤ p) (hi : p ≤ 1/2) :
    0 ≤ flat (row 0) p ∧ flat (row 0) p ≤ 2 := by
  have a := pressure 0 lo hi Rat.le_refl (show (0:Rat) ≤ 1 by decide +kernel)
  have b := Rat.mul_nonneg (coefficient 0).1 (sq_nn p)
  have e := flat_lip Rat.le_refl lo hi
  have k : flat (row 0) 0=2263/10000000 :=
    (agree (by decide +kernel)).trans curve_origin.1
  rw [loss,ite_eq_right (by decide : (0:Nat)≠5)] at a;grind

theorem true_zero (R b : Rat) (pos : 0 < R) :
    commitment 0 R b 0 0=b-R*flat (row 0) (b/R) := by
  have := Rat.div_mul_cancel (a:=b) (Rat.ne_of_gt pos)
  rw [commitment,guarantee,loss,show (0:Rat)/R=0 by rw [Rat.div_def,Rat.zero_mul],
    ite_eq_right (by decide : (0:Nat)≠5),Rat.mul_zero];grind

end OnlineRTSP.Listing

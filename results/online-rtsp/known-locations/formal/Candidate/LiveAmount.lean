import Candidate.SelectedPrice
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}


/-- The live obligation before committing a group.  A zero basis can only pass
the remaining credit.  In the terminal policy both guarantees are carried. -/
def blanket (R b H : Rat) := max (b-2*(b/R)*(b-H)) H

def amount (flat : Bool) (n : Nat) (R b H r : Rat) :=
  if R=0 then H else
  if flat then blanket R b H else
  if n<holdLimit then target R b H r else commitment 5 R b 0 r

def openBill (flat : Bool) (n : Nat) (R b H r : Rat) :=
  amount flat n R b H r-risk b-accrued n r

def locked (j : Nat) := decide (6≤j)
def nextBill (flat : Bool) (R b H r : Rat) := openBill flat 0 R b H r

theorem hold_positive : 0 < holdLimit := by decide +kernel

theorem accrued_zero (r : Rat) : accrued 0 r=0 := by
  unfold accrued;rw [show ((0:Nat):Rat)=0 by decide +kernel];grind

theorem first_charge (flat : Bool) (R b H r : Rat) :
    nextBill flat R b H r=amount flat 0 R b H r-risk b := by
  rw [nextBill,openBill,accrued_zero];grind

theorem current_charge (cur : Current R b H r W) (step : n<holdLimit) :
    openBill false n R b H r=target R b H r-risk b-accrued n r := by
  rw [openBill,amount,ite_eq_right (Rat.ne_of_gt cur.context.pos),ite_eq_right (by decide),
    ite_eq_left step]

theorem tail_entry (cur : Current R b H r W) :
    max (commitment 6 R b H r) H=blanket R b H := by
  rw [flat_target r cur.context,blanket]

theorem cost_constant (off : j≠5) (R b H r : Rat) :
    commitment j R b H 0=commitment j R b H r := by
  simp only [commitment,guarantee,loss,ite_eq_right off]

theorem to_next (pos : 0<R) (j0 : j<5) (b H r : Rat) :
    commitment j R b H 0≤amount false 0 R b H r := by
  rw [amount,ite_eq_right (Rat.ne_of_gt pos),ite_eq_right (by decide),
    ite_eq_left hold_positive,cost_constant (by omega : j≠5) R b H r]
  exact target_ge _ (by omega) pos b H r

theorem credit_to_next (pos : 0 ≤ R) (nn : 0 ≤ b) (maxB : b ≤ R/2) (credit : 0 ≤ H)
    (ids : j≤4 ∨ j=6 ∨ j=7) (r : Rat) :
    reserve j R b H ≤ amount (locked j) 0 R b H r := by
  by_cases empty : R=0
  · rw [reserve,ite_eq_left (Or.inr empty),amount,ite_eq_left empty];exact Rat.le_refl
  have p0 : 0 < R := by grind
  rcases ids with j0|rfl|rfl
  · rw [reserve,ite_eq_right (by grind : ¬ (j=7 ∨ R=0)),locked,decide_eq_false (by omega : ¬6≤j)]
    exact to_next p0 (by omega : j<5) ..
  · have cur : Current R b H R 0 := ⟨p0,Rat.le_refl,nn,maxB,credit,Rat.le_refl⟩
    rw [reserve,ite_eq_right (by grind : ¬(6=7 ∨ R=0)),amount,ite_eq_right empty,
      ite_eq_left (by decide),flat_target 0 cur.context,blanket]
    grind
  · rw [reserve,ite_eq_left (.inl rfl),amount,ite_eq_right empty,ite_eq_left (by decide),blanket]
    grind

theorem clip_box (pos : 0≤R) (nn : 0≤b) (H : Rat) :
    0 ≤ delayed b R ∧ delayed b R ≤ b ∧ delayed b R ≤ R/2 ∧ 0≤balance H b R := by
  unfold balance delayed;grind

theorem into_next (pos : 0≤R) (nn : 0≤b) (ids : j≤4 ∨ j=6 ∨ j=7) (H r : Rat) :
    payment j R b H-risk (delayed b R) ≤
      nextBill (locked j) R (delayed b R) (balance H b R) r := by
  have ⟨l,_,h,m⟩ := clip_box pos nn H
  have k := credit_to_next pos l h m ids r
  rw [first_charge,payment];grind

end OnlineRTSP.Listing


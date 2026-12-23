import Candidate.ChargeOk
namespace OnlineRTSP.Listing
open Deterministic
variable {f g : Poly2} {p h u v a b X z k : Rat} {i : Nat}
    {l : List (Rat × Rat)} {m : Model}


theorem charges_le (nn : 0 ≤ X) (hi : X ≤ 1) :
    0 ≤ X*(s1+s2*X) ∧ X*(s1+s2*X) ≤ s1+s2 := by
  obtain ⟨a,b,_⟩ := surcharge
  have p := Rat.mul_nonneg b nn
  have k := Rat.mul_le_mul_of_nonneg_left hi b
  have t := Rat.mul_le_mul_of_nonneg_right hi (show 0 ≤ s1+s2*X by grind)
  exact ⟨Rat.mul_nonneg nn (by grind),by grind⟩

theorem pressure (i : Nat) (lo : 0 ≤ p) (hi : p ≤ 1/2) (nn : 0 ≤ X) (lim : X ≤ 1) :
    (row i).price*sq p ≤ loss i p X := by
  have k := floor i lo hi
  have v := Rat.mul_le_mul_of_nonneg_right (charges_le nn lim).2 (sq_nn p)
  unfold lowerCoeff at k;unfold loss
  by_cases e : i=5
  · rw [ite_eq_left e,Rat.add_mul] at k;rw [ite_eq_left e];grind
  · rw [ite_eq_right e,Rat.add_zero] at k;rw [ite_eq_right e];grind

theorem paid_when_high (i : Nat) (lo : 0 ≤ p) (hi : p ≤ 1/2) (nn : 0 ≤ X)
    (lim : X ≤ 1) (ready : p ≤ h) :
    guarantee i p h X ≤ h := by
  have low := pressure i lo hi nn lim
  have cap := Rat.mul_le_mul_of_nonneg_right (coefficient i).2 lo
  have sp := Rat.mul_nonneg (show 0 ≤ 1-(row i).price*p by grind) (show 0 ≤ h-p by grind)
  unfold guarantee;unfold sq at *;grind

theorem five_price : (row 5).price=0 := by decide +kernel

theorem first_dominates (lo : 0 ≤ p) (hi : p ≤ 1/2) (h : Rat) :
    guarantee 5 p h 0 ≤ guarantee 0 p 0 0 := by
  have cap := transmit lo hi
  simp only [guarantee,loss,five_price,Rat.zero_mul,Rat.mul_zero];grind

theorem forced_leave (lo : 0 ≤ p) (hi : p ≤ 1/2) (nn : 0 ≤ X)
    (lim : X ≤ 1) (h : Rat) :
    guarantee 5 p h X ≤ guarantee 0 p 0 0+X := by
  have k := first_dominates lo hi h
  have t := Rat.mul_le_mul_of_nonneg_left hi lo
  have size : sq p ≤ 1 := by unfold sq;grind
  have d := Rat.mul_le_mul_of_nonneg_right (show s1+s2*X ≤ 1 by
    have := Rat.mul_le_mul_of_nonneg_left lim surcharge.2.1
    have := surcharge.2.2;grind) (sq_nn p)
  have v := Rat.mul_le_mul_of_nonneg_left
    (show (s1+s2*X)*sq p ≤ 1 by grind) nn
  simp only [guarantee,loss,five_price,ite_true,Rat.zero_mul,Rat.mul_zero] at k ⊢
  grind
end OnlineRTSP.Listing

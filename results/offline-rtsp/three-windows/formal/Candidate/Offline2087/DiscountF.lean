import Candidate.Offline2087.SecondPrice
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

open Tail (a z cap)
theorem amortize {d s h : Rat} (d₀ : d≤1) (n : a≤s) (_m : s<1)
    (pos : 0<h) (b : z≤h+(s-a)) :
    max 0 (d-s)/h ≤ max 0 (d-a)/(h+(s-a)) := by
  have u := Tail.z_pos
  have g : 0<h+(s-a) := by grind
  have f : (h+(s-a))*max 0 (d-s) ≤ h*max 0 (d-a) := by
    by_cases k : d≤s
    · rw [show max 0 (d-s)=0 by grind,Rat.mul_zero]
      exact Rat.mul_nonneg (Rat.le_of_lt pos) (by grind)
    have := Rat.mul_nonneg (show 0≤s-a by grind)
      (show 0≤h-(d-s) by unfold Tail.z at b;grind)
    rw [show max 0 (d-s)=d-s by grind,show max 0 (d-a)=d-a by grind]
    grind
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos pos g)
  rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm h _,
    ←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt g)]
  grind
end Offline2087.Follow

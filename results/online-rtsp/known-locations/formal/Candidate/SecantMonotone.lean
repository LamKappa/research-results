import Candidate.JetMin
namespace OnlineRTSP.Enclose
open Deterministic
variable {p q x y u v : Rat} {s t : Jet}


theorem active_sec (a : 0 ≤ x) (b : 0 ≤ y) : sec x y=x+y := by
  rw [sec,ite_eq_left ⟨a,b⟩]

theorem inactive_sec (a : x ≤ 0) (b : y ≤ 0) : sec x y=0 := by unfold sec;grind

theorem sec_nn (x y : Rat) : 0 ≤ sec x y := by
  by_cases p : 0 ≤ x
  · by_cases q : 0 ≤ y
    · rw [active_sec p q];grind
    · by_cases z : x ≤ 0
      · rw [inactive_sec z (by grind)];exact Rat.le_refl
      · exact (sec_cross (by grind) (by grind)).1
  · by_cases q : y ≤ 0
    · rw [inactive_sec (by grind) q];exact Rat.le_refl
    · rw [sec_skew];exact (sec_cross (by grind) (by grind)).1

theorem sec_up (p : x ≤ u) (y : Rat) : sec x y ≤ sec u y := by
  by_cases nx : 0 ≤ x
  · have nu := Rat.le_trans nx p
    by_cases ny : 0 ≤ y
    · rw [active_sec nx ny,active_sec nu ny];grind
    by_cases e : x ≤ 0
    · rw [inactive_sec e (by grind)];exact sec_nn ..
    have bound := (sec_cross (show 0 < x by grind) (show y < 0 by grind)).2
    have n := Rat.mul_nonneg (show 0 ≤ u-x by grind)
      (show 0 ≤ u+x-sec x y by grind)
    have k := sec_identity x y
    have w := sec_identity u y
    rw [show Deterministic.positive x=x by unfold Deterministic.positive;grind] at k
    rw [show Deterministic.positive u=u by unfold Deterministic.positive;grind] at w
    unfold sq at k w
    apply Rat.le_of_mul_le_mul_right _ (show 0 < u-y by grind);grind
  · by_cases ny : y ≤ 0
    · rw [inactive_sec (by grind) ny];exact sec_nn ..
    by_cases nu : 0 ≤ u
    · have bound := (sec_cross (show 0<y by grind) (show x<0 by grind)).2
      rw [sec_skew] at bound
      rw [active_sec nu (by grind)];grind
    have e := Rat.mul_nonneg (show 0 ≤ u-x by grind) (sec_nn x y)
    have k := sec_identity x y
    have w := sec_identity u y
    rw [show Deterministic.positive x=0 by unfold Deterministic.positive;grind] at k
    rw [show Deterministic.positive u=0 by unfold Deterministic.positive;grind] at w
    apply Rat.le_of_mul_le_mul_right _ (show 0 < y-u by grind);grind

theorem invert_sec (x y : Rat) : sec x y-sec (-x) (-y)=x+y := by
  have h (x : Rat) : sq (Deterministic.positive x)+sq (Deterministic.positive (-x))=x*x := by
    unfold sq Deterministic.positive;grind
  by_cases same : x=y
  · subst y
    by_cases p : 0 ≤ x
    · rw [active_sec p p,inactive_sec (by grind) (by grind)];grind
    · have b : 0 ≤ -x := by grind
      rw [active_sec b b,inactive_sec (by grind) (by grind)];grind
  · have a := sec_identity x y
    have b := sec_identity (-x) (-y)
    have k := h x;have t := h y
    have z : 0 < x-y ∨ 0 < y-x := by grind
    rcases z with z|z <;> apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ z <;> grind

theorem sec_gradient (x y u : Rat) :
    ∃ m : Rat, 0 ≤ m ∧ m ≤ 1 ∧ sec x y-sec u y=m*(x-u) := by
  have e (a b c d : Rat) (lo : b ≤ a) (i : d ≤ c) (hi : c-d ≤ a-b) :
      ∃ m : Rat, 0 ≤ m ∧ m ≤ 1 ∧ c-d=m*(a-b) := by
    obtain ⟨m,n,k,v⟩ := fitting (show 0 ≤ c-d by grind) hi
    exact ⟨m,n,k,by grind⟩
  have t := invert_sec x y
  have q := invert_sec u y
  by_cases low : u ≤ x
  · have := sec_up (show -x ≤ -u by grind) (-y)
    exact e x u _ _ low (sec_up low y) (by grind)
  · have := sec_up (show -u ≤ -x by grind) (-y)
    obtain ⟨m,h,j,r⟩ := e u x (sec u y) (sec x y) (by grind) (sec_up (by grind) y) (by grind)
    exact ⟨m,h,j,by grind⟩

end OnlineRTSP.Enclose

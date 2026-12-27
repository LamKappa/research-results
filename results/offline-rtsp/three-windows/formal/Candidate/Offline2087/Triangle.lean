import Candidate.Offline2087.Timetable
namespace Offline2087.Color.System
open OnlineRTSP OnlineRTSP.Network
variable {C V : Type} [DecidableEq C] {b : System C V} {s : Rat}

def sky (s x : Rat) := max 0 (x-s)*max 0 (x-s)

theorem sky_increment {x u : Rat} (n : 0≤u) :
    sky s x+2*(max 0 (x-s)*u) ≤ sky s (x+u) := by
  unfold sky
  by_cases k : x≤s
  · rw [show max 0 (x-s)=0 by grind]
    have := Tail.nonneg_sq (max 0 (x+u-s))
    grind
  · rw [show max 0 (x-s)=x-s by grind,show max 0 (x+u-s)=x+u-s by grind]
    have := Tail.nonneg_sq u
    grind

theorem Schedule.triangle (h : b.Schedule) (sn : 0≤s) (sl : s≤1) :
    2*sumOn b.labels (fun i => max 0 (b.moment i-s)*b.budget i)≤(1-s)*(1-s) := by
  have aux {pre l : List C} (e : b.labels=pre++l) :
      sky s (sumOn pre b.budget)+2*sumOn l (fun i => max 0 (b.moment i-s)*b.budget i)
        ≤ sky s 1 := by
    induction l generalizing pre with
    | nil =>
      have z : pre=b.labels := by rw [e,List.append_nil]
      rw [z,h.full]
      change _+2*0≤_;grind
    | cons i l ih =>
      have t := ih (pre:=pre++[i]) (by rw [e,List.append_assoc,List.singleton_append])
      rw [sum_append,show sumOn [i] b.budget=b.budget i by exact Rat.add_zero _] at t
      have k := sky_increment (s:=s) (x:=sumOn pre b.budget) (h.funded i)
      change _+2*(max 0 (b.moment i-s)*b.budget i+
        sumOn l (fun i => max 0 (b.moment i-s)*b.budget i))≤_
      rw [(h.location e).2];grind
  have z := aux (pre:=[]) (l:=b.labels) rfl
  rw [show sumOn ([] : List C) b.budget=0 by rfl,sky,sky,
    show max 0 (0-s)=0 by grind,show max 0 (1-s)=1-s by grind] at z
  grind
end Offline2087.Color.System

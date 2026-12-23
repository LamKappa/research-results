import Candidate.TwoPaths
import Candidate.PriceSelector
namespace OnlineRTSP

def staticAllowance : Rat := 1+6/100000000000000000000

theorem noGroup_case {A C s : Rat} (h : 0 ≤ C) (u : s ≤ staticAllowance*C) (w : A ≤ C+s) :
    A ≤ 213/100*C ∧ A ≤ 219/100*C := by
  unfold staticAllowance at u
  grind

theorem scale_transfer {u A C k : Rat} (p : 0 < u) (h : A/u ≤ k*(C/u)) : A ≤ k*C := by
  have d := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p), Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt p)] at d
  exact d

theorem random_large_case {A C x : Rat} (u : 1+x ≤ staticAllowance*C)
    (large : 3 ≤ x) (w : A ≤ C+x+3/2) : A ≤ 213/100*C := by
  unfold staticAllowance at u
  grind

namespace Deterministic
def slackCost (C : Rat) := C/100000000000
def baseGap (x C : Rat) := max (1+x) C-(1+x)
def totalGap (x C : Rat) := baseGap x C + 101*slackCost C
def smallError (C diameter : Rat) := C/100000000 + 1000000000000000000*diameter

theorem already_released {A C x : Rat} (u : 1+x ≤ staticAllowance*C)
    (pos : 0 ≤ x) (w : A ≤ 1+x+116/100) : A ≤ 219/100*C := by
  unfold staticAllowance at u
  grind

theorem with_errors {C A x diameter : Rat} (h : 0 ≤ C) (u : 1+x ≤ staticAllowance*C)
    (ds : diameter ≤ C/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (endBound : A ≤ (2+alpha)*max (1+x) C + (202+100*alpha)*slackCost C +
        smallError C diameter) :
    A ≤ 219/100*C := by
  unfold staticAllowance at u
  unfold alpha slackCost smallError at endBound
  grind

theorem long_case {C A x diameter E R s : Rat}
    (h : 0 ≤ C) (u : 1+x ≤ staticAllowance*C) (ds : diameter ≤ C/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (long : 45/100 ≤ x)
    (back : A ≤ 1+x+baseGap x C+E+s+R)
    (list : E+R ≤ 254890774929/200000000000+totalGap x C+x-s+smallError C diameter) :
    A ≤ 219/100*C := by
  apply with_errors h u ds
  unfold totalGap baseGap slackCost at *
  unfold alpha
  grind

/-- Both entrances use the original value of d, never d plus the later
    deferral. Here C, A and the diameter are in the same normalized units. -/
theorem short_case {Route : Type} {p : Launch} {z : Proposal Route}
    {C A diameter d E R s raw : Rat}
    (h : 0 ≤ C) (u : 1+p.x ≤ staticAllowance*C) (ds : diameter ≤ C/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (time : d ≤ baseGap p.x C+100*slackCost C)
    (sc : shortcutOK p z s) (entry : Entry) (wait : 0 ≤ addTime entry)
    (endTime : A ≤ 1+p.x+max (baseGap p.x C) (d+addTime entry)+E+s+R)
    (list : E+R ≤ raw-addTime entry + Extension (totalGap p.x C) d p z s entry +
        smallError C diameter)
    (pass : raw-addTime entry-rebateUsed p z entry ≤ limit p z d) :
    A ≤ 219/100*C := by
  apply with_errors h u ds
  have t : 0 ≤ slackCost C := by unfold slackCost;grind
  have dp : d ≤ totalGap p.x C := by unfold totalGap;grind
  have gp : baseGap p.x C ≤ totalGap p.x C := by unfold totalGap;grind
  have f := pay_returns sc entry wait dp gp endTime list
  unfold limit alpha at pass
  unfold totalGap at f
  unfold baseGap at f time
  unfold alpha
  grind

end Deterministic
end OnlineRTSP

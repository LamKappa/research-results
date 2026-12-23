import Candidate.OnlineSegments
namespace OnlineRTSP.Refill
variable {P a q B u w t : Rat}

def lineSlope (P a t : Rat) :=
  let u := 1-P
  let D := P+2*u*t
  2*((1-a)*P+2*u)/(D*D)

def lineValue (P a t w : Rat) :=
  2*(1-(1-a)*t)/(P+2*(1-P)*t)+lineSlope P a t*(t-w)

def upperLoss (P a q t w : Rat) := (2+a)*q-a-(q-(1-P))*lineValue P a t w
def atLoss (P a q w : Rat) :=
  let z := ratioStart P q w
  2*z*w+2*(q-z)-a*(1-q+2*z*w)

theorem line_lower {c D slope k : Rat} (den : D=P+2*u*t) (pos : 0 < D)
    (up : 0 ≤ slope) (nn : 0 ≤ u)
    (at0 : k*D=2*(1-c*t)) (s0 : slope*(D*D)=2*(c*P+2*u)) (w : Rat) :
    (P+2*u*w)*(k+slope*(t-w)) ≤ 2*(1-c*w) := by
  have grad : slope*D=2*(c+u*k) := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ pos <;>
      have eq := congrArg (fun z => u*z) at0 <;> rw [den] at * <;> grind
  have pay := Rat.mul_nonneg (Rat.mul_nonneg nn up) (show 0 ≤ (w-t)*(w-t) by
    by_cases low : 0 ≤ w-t
    · exact Rat.mul_nonneg low low
    · have := Rat.mul_nonneg (show 0 ≤ t-w by grind) (show 0 ≤ t-w by grind);grind)
  have eq := congrArg (fun z => (w-t)*z) grad
  rw [den] at at0 eq;grind

theorem support_line (p0 : 0 < P) (p1 : P ≤ 1) (lim : a ≤ 1) (nt : 0 ≤ t) (w : Rat) :
    (P+2*(1-P)*w)*lineValue P a t w ≤ 2*(1-(1-a)*w) := by
  let D := P+2*(1-P)*t
  let v := 2*((1-a)*P+2*(1-P))
  have r : 0 ≤ 1-P := by grind
  have pos : 0 < D := by
    have := Rat.mul_nonneg r nt;unfold D;grind
  have pro := Rat.mul_pos pos pos
  have nn : 0 ≤ v := by
    have := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (Rat.le_of_lt p0)
    unfold v;grind
  have fee := Rat.div_mul_cancel (a:=v) (Rat.ne_of_gt pro)
  have inc : 0 ≤ v/(D*D) := by
    apply Rat.le_of_mul_le_mul_right _ pro;rw [Rat.zero_mul,fee];exact nn
  exact line_lower (t:=t) (P:=P) (c:=1-a) (u:=1-P) rfl pos inc r
    (Rat.div_mul_cancel (a:=2*(1-(1-a)*t)) (Rat.ne_of_gt pos)) fee w

theorem tangent (p0 : 0 < P) (p1 : P ≤ 1) (lim : a ≤ 1) (nt : 0 ≤ t)
    (later : 1-P ≤ q) (q1 : q ≤ 1) (nw : 0 ≤ w) :
    atLoss P a q w ≤ upperLoss P a q t w := by
  obtain ⟨n,_,eq⟩ := ratio_ceiling p0 p1 later q1 nw
  have v := Rat.mul_le_mul_of_nonneg_left (support_line p0 p1 lim nt w) n
  rw [←Rat.mul_assoc,eq] at v
  dsimp only [atLoss,upperLoss];grind
end OnlineRTSP.Refill

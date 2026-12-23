import Candidate.RowSigns
namespace OnlineRTSP.Deterministic

def capRate (q : Rat) := min (2*q) (q+1/2)

theorem cap_pos {q : Rat} (h : 0 < q) : 0 < capRate q := by unfold capRate;grind

theorem good_den {a : Row} (h : a.good) : 0 < 1+a.intercept ∧ 0 < 1+a.intercept-a.discount := by
  obtain ⟨_,_,t,_,u⟩ := h
  grind

theorem mul_quotient_pos {x y u : Rat} (d : 0 < y) :
    0 < x/y+u ↔ 0 < x+y*u := by
  have e : (x/y+u)*y=x+y*u := by
    rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt d)];grind
  constructor
  · intro h
    have n := Rat.mul_pos h d
    rwa [e] at n
  · intro h
    by_cases k : 0 < x/y+u
    · exact k
    · have u := Rat.mul_le_mul_of_nonneg_right (show x/y+u ≤ 0 by grind) (Rat.le_of_lt d)
      grind

/-- The intercept left after removing loss h and normalizing by 1+u. -/
def baseOffer (l : Row) (R F V sigma w : Rat) :=
  R + ((l.slope-1)*F - V - sigma - (l.intercept+l.slope)*w)/(1+l.intercept)

theorem base_identity {a : Row} (good : a.plain) (R F V sigma w h : Rat) :
    0 < R-F+h+a.cost (R-w+h) (F-w) 0-V-sigma ↔
      0 < baseOffer a R F V sigma w+h := by
  have pos := (good_den good.1).1
  unfold baseOffer
  rw [show R + ((a.slope-1)*F-V-sigma-(a.intercept+a.slope)*w)/(1+a.intercept)+h =
    ((a.slope-1)*F-V-sigma-(a.intercept+a.slope)*w)/(1+a.intercept)+(R+h) by grind,
    mul_quotient_pos pos]
  unfold Row.cost
  grind

/-- This is the endpoint replacement in the child comparison. It
    permits a negative formal lower endpoint. -/
theorem two_child {a b u v e s x y : Rat}
    (p : x ≤ e) (q : y ≤ e)
    (failure : 0 < (a+u*x)+(b+v*y)+s) :
    0 < (a+u*e)+(b+v*(x+y-e))+s ∨
    0 < (b+v*e)+(a+u*(x+y-e))+s := by
  by_cases h : v ≤ u
  · have := Rat.mul_nonneg (show 0 ≤ u-v by grind) (show 0 ≤ e-x by grind)
    left;grind
  · have := Rat.mul_nonneg (show 0 ≤ v-u by grind) (show 0 ≤ e-y by grind)
    right;grind

theorem child_pressure (a b : Row) (R F V sigma : Rat) {x y e l m : Rat}
    (p : x ≤ e) (q : y ≤ e)
    (fail : 0 < baseOffer a R F V sigma x + l)
    (fail' : 0 < baseOffer b R F V sigma y + m) :
    0 < baseOffer a R F V sigma e + baseOffer b R F V sigma (x+y-e) + (l+m) ∨
    0 < baseOffer b R F V sigma e + baseOffer a R F V sigma (x+y-e) + (l+m) := by
  let u := fun t : Row => -(t.intercept+t.slope)/(1+t.intercept)
  let w := fun t : Row => baseOffer t R F V sigma 0
  have f (t v) : baseOffer t R F V sigma v = w t+u t*v := by
    unfold w u baseOffer
    simp only [Rat.div_def];grind
  rw [f a x] at fail
  rw [f b y] at fail'
  rw [f a e,f b (x+y-e),f b e,f a (x+y-e)]
  exact two_child p q (by grind)

/-- Failure of a mixed physical test forces (42). -/
theorem mixed_pressure {beta k h H ro : Rat} (g : Rat)
    (pos : 0 < beta) (lo : 0 ≤ H) (hi : H ≤ ro) (f : 0 < k+beta*h+H) :
    0 < (k+max 0 (1-g*beta)*ro)/beta + (h+g*H) := by
  rw [mul_quotient_pos pos]
  have up : (1-g*beta)*H ≤ max 0 (1-g*beta)*ro := by
    have s := Rat.mul_le_mul_of_nonneg_right (show 1-g*beta ≤ max 0 (1-g*beta) by grind) lo
    have t := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ max 0 (1-g*beta) by grind)
    exact Rat.le_trans s t
  grind

/-- A posteriori weaker time certificates include D+y', which can be
    negative. No negative waiting time is executed. -/
theorem entry_pressure {c beta b d e X price : Rat} (pc : 0 < c) (pb : 0 < beta)
    (slope : b ≤ 1) (weaker : e ≤ d)
    (fail : 0 < X-(1-b)*d+beta*(c*price)) :
    0 < (X-(1-b)*e)/(beta*c)+price := by
  rw [mul_quotient_pos (Rat.mul_pos pb pc)]
  have a := Rat.mul_le_mul_of_nonneg_left weaker (show 0 ≤ 1-b by grind)
  grind

theorem stamp_relax {a stamp s delta E bound : Rat}
    (na : 0 ≤ a) (z : 0 ≤ stamp) (b : 0 ≤ bound) (sd : s ≤ delta)
    (ev : s+E ≤ delta) (up : E ≤ bound) :
    a*s+stamp*E-max 0 (stamp-a)*bound ≤ a*delta := by
  by_cases q : E ≤ 0
  · have v := Rat.mul_le_mul_of_nonneg_left sd na
    have w := Rat.mul_le_mul_of_nonneg_left q z
    have u := Rat.mul_nonneg (show 0 ≤ max 0 (stamp-a) by grind) b
    grind
  · have v := Rat.mul_le_mul_of_nonneg_left ev na
    have w := Rat.mul_le_mul_of_nonneg_right (show stamp-a ≤ max 0 (stamp-a) by grind)
      (show 0 ≤ E by grind)
    have u := Rat.mul_le_mul_of_nonneg_left up (show 0 ≤ max 0 (stamp-a) by grind)
    grind

theorem stamped_pressure {c beta b d s X price stamp E bound : Rat} (pc : 0 < c)
    (pb : 0 < beta) (slope : b ≤ 1) (z : 0 ≤ stamp) (n : 0 ≤ bound) (sd : s ≤ d)
    (ev : s+E ≤ d) (up : E ≤ bound) (fail : 0 < X-(1-b)*d+beta*(c*price)) :
    0 < (X-(1-b)*s)/(beta*c)+price-stamp*E +
        max 0 (stamp-(1-b)/(beta*c))*bound := by
  have denom := Rat.mul_pos pb pc
  have non : 0 ≤ (1-b)/(beta*c) := div_nn denom (by grind)
  have r := stamp_relax non z n sd ev up
  have w := entry_pressure pc pb slope Rat.le_refl fail
  simp only [Rat.div_def] at *
  grind

end OnlineRTSP.Deterministic

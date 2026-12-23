import Candidate.Simplex

namespace OnlineRTSP.Deterministic

/-- The two knots .325 and .40 have zero contribution on [0,.28]. -/
def positive (x : Rat) := max 0 x
def sq (x : Rat) := x*x
def initial (x : Rat) :=
  2263+80083*x+15869579*sq x+1127745*sq (positive (x-14/100))+
    1048927*sq (positive (x-21/100))+2543864*sq (positive (x-27/100))

def curve (x : Rat) := initial x/10000000
def gradient (x : Rat) :=
  (80083+2*(15869579*x+1127745*positive (x-14/100)+
     1048927*positive (x-21/100)+2543864*positive (x-27/100)))/10000000

theorem curve_original {x : Rat} (h : x ≤ 28/100) :
    curve x =
      (initial x + 1530984*sq (positive (x-325/1000)) -
        6892464*sq (positive (x-4/10)))/10000000 := by
  have h1 : positive (x-325/1000) = 0 := by unfold positive;grind
  have h2 : positive (x-4/10) = 0 := by unfold positive;grind
  rw [h1,h2,curve]; unfold sq;grind

theorem sq_nn (x : Rat) : 0 ≤ sq x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have := Rat.mul_nonneg n n
    unfold sq;grind

theorem hinge_square (x t : Rat) :
    let v := sq (positive x)-sq (positive t)-2*positive t*(x-t)
    0 ≤ v ∧ v ≤ sq (x-t) := by
  have u := sq_nn (x-t)
  have a := sq_nn x
  have b := sq_nn t
  by_cases h : 0 ≤ x
  · have xx : positive x=x := by unfold positive;grind
    by_cases e : 0 ≤ t
    · have tt : positive t=t := by unfold positive;grind
      simp only [xx,tt];unfold sq at *;grind
    · have tt : positive t=0 := by unfold positive;grind
      have p := Rat.mul_nonneg h (show 0 ≤ -t by grind)
      simp only [xx,tt];unfold sq at *;grind
  · have xx : positive x=0 := by unfold positive;grind
    by_cases e : 0 ≤ t
    · have tt : positive t=t := by unfold positive;grind
      have p := Rat.mul_nonneg e (show 0 ≤ -x by grind)
      simp only [xx,tt];unfold sq at *;grind
    · have tt : positive t=0 := by unfold positive;grind
      simp only [xx,tt];unfold sq at *;grind

theorem curved_error (x t k : Rat) :
    let v := sq (positive (x-k))-sq (positive (t-k))-2*positive (t-k)*(x-t)
    0 ≤ v ∧ v ≤ sq (x-t) := by
  have q := hinge_square (x-k) (t-k)
  rw [show x-k-(t-k)=x-t by grind] at q
  exact q

theorem fit_error (x t : Rat) :
    0 ≤ curve x-curve t-gradient t*(x-t) ∧
    curve x-curve t-gradient t*(x-t) ≤ 21/10*sq (x-t) := by
  have v := sq_nn (x-t)
  have a := curved_error x t (14/100)
  have b := curved_error x t (21/100)
  have c := curved_error x t (27/100)
  unfold curve gradient initial
  unfold sq at *
  grind

theorem curve_origin : curve 0 = 2263/10000000 ∧ gradient 0 = 80083/10000000 := by
  unfold curve initial sq gradient positive
  grind

theorem curve_end :
    curve (28/100) = 12963591643/100000000000 ∧
    gradient (28/100) = 94805429/100000000 ∧
    3/2*(1-28/100+curve (28/100))=254890774929/200000000000 := by
  unfold curve initial sq gradient positive
  grind

theorem gradient_up {x y : Rat} (h : x ≤ y) : gradient x ≤ gradient y := by
  have pos (k : Rat) : positive (x-k) ≤ positive (y-k) := by unfold positive;grind
  have a:= pos (14/100);have b:=pos (21/100);have c:=pos (27/100)
  unfold gradient
  grind

theorem slope_bounds {x : Rat} (l : 0 ≤ x) (r : x ≤ 28/100) :
    0 ≤ gradient x ∧ gradient x ≤ 1 := by
  have a := gradient_up l
  have b := gradient_up r
  have c := curve_origin.2
  have d := curve_end.2.1
  grind

theorem chord {l x h : Rat} (low : l ≤ x) (high : x ≤ h)
    {a b : Rat} (left : curve l ≤ a+b*l) (right : curve h ≤ a+b*h) :
    curve x ≤ a+b*x := by
  have u := (fit_error l x).1
  have v := (fit_error h x).1
  by_cases d : gradient x ≤ b
  · have w := Rat.mul_nonneg (show 0 ≤ b-gradient x by grind) (show 0 ≤ x-l by grind)
    grind
  · have w := Rat.mul_nonneg (show 0 ≤ gradient x-b by grind) (show 0 ≤ h-x by grind)
    grind

end OnlineRTSP.Deterministic

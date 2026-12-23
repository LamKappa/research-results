import Candidate.Functional
namespace OnlineRTSP.Deterministic

def magnitude (i : Int) := if i < 0 then -i else i
def scaleD : Rat := 100000000000000
def floorD (x : Rat) := (scaleD*x).floor
def conservative (a b : Int) := a*b + magnitude a + magnitude b + 1

theorem slack_floor (x : Rat) :
    0 ≤ scaleD*x - (floorD x:Rat) ∧ scaleD*x - (floorD x:Rat) ≤ 1 := by
  have l := Rat.floor_le (scaleD*x)
  have h := Rat.lt_floor_add_one (scaleD*x)
  rw [Rat.intCast_add] at h
  unfold floorD;grind

theorem signed_tail (i : Int) {x : Rat} (h : 0 ≤ x) (t : x ≤ 1) :
    (i:Rat)*x ≤ (magnitude i : Rat) := by
  unfold magnitude;split
  · rename_i n
    have u := Rat.intCast_le_intCast.mpr (show i ≤ 0 by omega)
    have c := Rat.mul_le_mul_of_nonneg_right u h
    rw [Rat.intCast_neg];grind
  · rename_i n
    have u := Rat.intCast_le_intCast.mpr (show 0 ≤ i by omega)
    have c := Rat.mul_le_mul_of_nonneg_left t (show 0 ≤ (i:Rat) by grind)
    grind

theorem conservative_mul (x y : Rat) :
    x*y*(scaleD*scaleD) ≤ (conservative (floorD x) (floorD y):Rat) := by
  obtain ⟨nx,bx⟩ := slack_floor x
  obtain ⟨ny,by'⟩ := slack_floor y
  have p := signed_tail (floorD x) ny by'
  have q := signed_tail (floorD y) nx bx
  have e := Rat.mul_le_mul_of_nonneg_right bx ny
  simp only [conservative,Rat.intCast_mul,Rat.intCast_add]
  grind

def up4 (a b : Point) :=
  let p i := conservative (floorD (a i)) (floorD (b i))
  p 0 + p 1 + p 2 + p 3

theorem up4_bound (a b : Point) : dot a b*(scaleD*scaleD) ≤ (up4 a b:Rat) := by
  have e (i) := conservative_mul (a i) (b i)
  have p:=e 0;have q:=e 1;have r:=e 2;have t:=e 3
  simp only [dot,up4,Rat.intCast_add]
  grind

def up16 (a z : Record16) :=
  let step := fun x y => conservative (floorD x) (floorD y)
  step a.origin z.origin + step a.x z.x + step a.R z.R + step a.F z.F +
    step a.V z.V + step a.sigma z.sigma + step a.y z.y + up4 a.remain z.remain +
    step a.reserve z.reserve + up4 a.masses z.masses

theorem up16_bound (a z : Record16) :
    products a z*(scaleD*scaleD) ≤ (up16 a z:Rat) := by
  have h0 := conservative_mul a.origin z.origin
  have h1 := conservative_mul a.x z.x
  have h2 := conservative_mul a.R z.R
  have h3 := conservative_mul a.F z.F
  have h4 := conservative_mul a.V z.V
  have h5 := conservative_mul a.sigma z.sigma
  have h6 := conservative_mul a.y z.y
  have h7 := up4_bound a.remain z.remain
  have h8 := conservative_mul a.reserve z.reserve
  have h9 := up4_bound a.masses z.masses
  simp only [products,up16,Rat.intCast_add]
  grind

/-- Round up to a multiple of 10^(-12). Lean's Int division is
    Euclidean, so the formula works for negative totals too. -/
def roundUpper (v : Int) := -((-v)/10000000000000000)
def scalarUpper (x : Int) : Rat := (roundUpper x:Rat)/1000000000000

theorem integer_step (v : Int) : v ≤ roundUpper v*10000000000000000 ∧
    roundUpper v*10000000000000000 < v+10000000000000000 := by
  unfold roundUpper;omega

theorem upper_dot (a z : Record16) : products a z ≤ scalarUpper (up16 a z) := by
  have d := Rat.intCast_le_intCast.mpr (integer_step (up16 a z)).1
  have c := up16_bound a z
  unfold scaleD at c
  rw [Rat.intCast_mul] at d
  unfold scalarUpper
  grind

end OnlineRTSP.Deterministic

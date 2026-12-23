import Candidate.LinearColumns
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
theorem floor_pair (x y : Rat) :
    floorD x+floorD y≤floorD (x+y) ∧ floorD (x+y)≤floorD x+floorD y+1 := by
  have a := Rat.floor_le (scaleD*x)
  have b := Rat.floor_le (scaleD*y)
  have f := Rat.lt_floor_add_one (scaleD*x)
  have g := Rat.lt_floor_add_one (scaleD*y)
  rw [Rat.intCast_add,Rat.intCast_one] at f g
  unfold floorD
  constructor
  · apply Rat.le_floor_iff.mpr
    rw [Rat.intCast_add];grind
  · have v := Rat.floor_le (scaleD*(x+y))
    have less : ((scaleD*(x+y)).floor:Rat)<
        (((scaleD*x).floor+(scaleD*y).floor+2:Int):Rat) := by
      rw [Rat.intCast_add,Rat.intCast_add,Rat.intCast_ofNat];grind
    have := Rat.intCast_lt_intCast.mp less
    omega

theorem upward_pair {x y u : Int} (a : x+y≤u) (b : u≤x+y+1) (z : Int) :
    conservative u z≤conservative x z+conservative y z := by
  have e : u=x+y ∨ u=x+y+1 := by omega
  rcases e with rfl|rfl <;> simp only [conservative,Int.add_mul,Int.one_mul,magnitude] <;> omega

theorem add_raw (x y z : Rat) :
    conservative (floorD (x+y)) (floorD z) ≤
      conservative (floorD x) (floorD z)+conservative (floorD y) (floorD z) :=
  upward_pair (floor_pair x y).1 (floor_pair x y).2 _

theorem add_vec (x y z : Point) :
    up4 (fun i => x i+y i) z ≤ up4 x z+up4 y z := by
  have p (i) := add_raw (x i) (y i) (z i)
  have t := p 0;have u := p 1;have v := p 2;have w := p 3
  simp only [up4];omega

theorem upper_pair (x y : Fee) (z : Record16) :
    up16 (x.plus y).line z ≤ up16 x.line z+up16 y.line z := by
  have a := add_raw x.line.origin y.line.origin z.origin
  have b := add_raw x.line.x y.line.x z.x
  have c := add_raw x.line.R y.line.R z.R
  have d := add_raw x.line.F y.line.F z.F
  have e := add_raw x.line.V y.line.V z.V
  have f := add_raw x.line.sigma y.line.sigma z.sigma
  have g := add_raw x.line.y y.line.y z.y
  have h := add_vec x.line.remain y.line.remain z.remain
  have i := add_raw x.line.reserve y.line.reserve z.reserve
  have j := add_vec x.line.masses y.line.masses z.masses
  simp only [up16,Fee.plus];omega

theorem sum_ceil {x y z : Int} (le : z≤x+y) :
    scalarUpper z≤scalarUpper x+scalarUpper y := by
  have b := (integer_step z).2
  have a := (integer_step x).1
  have c := (integer_step y).1
  have h := Rat.intCast_le_intCast.mpr (show roundUpper z≤roundUpper x+roundUpper y by omega)
  rw [Rat.intCast_add] at h;unfold scalarUpper;grind

end OnlineRTSP.Deterministic.Columns


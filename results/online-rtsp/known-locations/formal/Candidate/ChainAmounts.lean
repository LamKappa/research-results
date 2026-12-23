import Candidate.ShareFloor
namespace OnlineRTSP.Enclose
open Listing Refill Deterministic

def sixtyFour := const (pt (64*quantum))
def exp32 (c : Code) :=
  (one.sub ((alpha c).div sixtyFour)).squared.squared.squared.squared.squared
def onset (c : Code) := one.sub (exp32 c)
def divisor (c : Code) := (exp32 c).add ((twice.mul (onset c)).mul (tilt c))
def inclination (c : Code) :=
  (twice.mul (((one.sub (alpha c)).mul (exp32 c)).add (twice.mul (onset c)))).div
    (divisor c).squared
def intercept (c : Code) :=
  ((twice.mul (one.sub ((one.sub (alpha c)).mul (tilt c)))).div (divisor c)).add
    ((inclination c).mul (tilt c))
def chainTest (c : Code) (t : Tile) :=
  decide (c.chain=0) || ((divisor c).positive && (divisor c).squared.positive &&
    decide ((onset c).val.hi ≤ (request c t).val.lo))
def adjust (c : Code) (t : Tile) := (request c t).sub (onset c)
def flatCharge (c : Code) (t : Tile) :=
  if c.chain=0 then zero else
  ((((twice.add (alpha c)).mul (request c t)).sub (alpha c)).sub ((adjust c t).mul (intercept c)))
def steepCharge (c : Code) (t : Tile) :=
  let q := request c t
  if c.chain=0 then (twice.mul q).minor (q.add half) else (adjust c t).mul (inclination c)

variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem power32 (x : Rat) : sq (sq (sq (sq (sq x))))=x^32 := by
  unfold sq;grind

theorem mark32 (c : Code) (t : Tile) (p X : Rat) :
    Marks t p X (exp32 c) (power c.a) := by
  have s : Marks t p X sixtyFour 64 := ⟨_,const_ok (by unfold Band.good;decide +kernel) ..⟩
  have v := (m1 ..).sub ((installment t p X c).div s (by decide +kernel))
  exact v.sq.sq.sq.sq.sq.move (power32 _)

theorem markD (c : Code) (t : Tile) (p X : Rat) :
    Marks t p X (divisor c) (power c.a+2*(1-power c.a)*c.omega) := by
  have m := mark32 c t p X
  exact m.add (((m2 ..).mul ((m1 ..).sub m)).mul (direction ..))

theorem markSlope (ok : (divisor c).squared.positive=true) (t : Tile) (p X : Rat) :
    Marks t p X (inclination c) (lineSlope (power c.a) c.a c.omega) := by
  have m := mark32 c t p X
  have a := (m1 ..).sub (installment t p X c)
  exact ((m2 ..).mul ((a.mul m).add ((m2 ..).mul ((m1 ..).sub m)))).div (markD c t p X).sq ok

theorem markBase (d : (divisor c).positive=true) (e : (divisor c).squared.positive=true)
    (t : Tile) (p X : Rat) :
    Marks t p X (intercept c) (lineValue (power c.a) c.a c.omega 0) := by
  have a := (m1 ..).sub (installment t p X c)
  have g := direction t p X c
  have w := ((m2 ..).mul ((m1 ..).sub (a.mul g))).div (markD c t p X) d
  rw [lineValue,show c.omega-0=c.omega by grind];exact w.add ((markSlope e t p X).mul g)

structure Charge (c : Code) (t : Tile) (p X : Rat) : Prop where
  fit : c.a≠0 → 1-power c.a ≤ c.q p X
  split : ∃ u v, Marks t p X (flatCharge c t) u ∧ Marks t p X (steepCharge c t) v ∧
    ∀ w, chargeLine (c.q p X) c.a c.omega w=u+v*w

theorem charged (z : Portion c t p X) (ok : chainTest c t=true) : Charge c t p X := by
  by_cases r : c.chain=0
  · have e := chain_zero.mpr r
    refine ⟨fun k => False.elim (k e),0,rate (c.q p X),?_,?_,?_⟩
    · rw [flatCharge,ite_eq_left r];exact mz ..
    · rw [steepCharge,ite_eq_left r];exact ((m2 ..).mul z.Q).minor (z.Q.add (mh ..))
    · intro w;rw [chargeLine,ite_eq_left e];grind
  simp only [chainTest,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨d,g⟩,f⟩ := ok.resolve_left r
  have start := (m1 ..).sub (mark32 c t p X)
  have w := z.Q.sub start
  have a := installment t p X c
  have val := ((((m2 ..).add a).mul z.Q).sub a).sub (w.mul (markBase d g t p X))
  have v := w.mul (markSlope g t p X)
  constructor
  · exact fun _ => start.order z.Q f
  · simp only [flatCharge,steepCharge,ite_eq_right r]
    refine ⟨_,_,val,v,?_⟩
    intro u
    rw [chargeLine,ite_eq_right (mt chain_zero.mp r),upperLoss,lineValue,lineValue]
    grind

end OnlineRTSP.Enclose

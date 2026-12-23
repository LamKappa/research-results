import Candidate.RangeProduct
namespace OnlineRTSP.Enclose
open Deterministic
variable {i j l h : Int} {a b c x y u v z p q : Rat}

variable {f g t : Band}


theorem divHigh (m : g.good y) (p : 0 < g.lo) (i : Int) :
    read i ≤ read (roundHi (i*quantum) (if 0<i then g.lo else g.hi))*y := by
  have k := divLow m p (-i)
  rw [Int.neg_mul,read_neg] at k
  simp only [show -i<0 ↔ 0<i by omega] at k
  rw [roundHi,read_neg]
  unfold roundLo at k
  grind

theorem Band.good.div (u : f.good x) (v : g.good y) (p : g.pos=true) :
    (f.quotient g).good (x/y) := by
  have h := v.pos p
  have y0 : 0 < g.lo := of_decide_eq_true p
  constructor
  · apply Rat.le_of_mul_le_mul_right _ h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]
    exact Rat.le_trans (divLow v y0 _) u.1
  · apply Rat.le_of_mul_le_mul_right _ h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]
    exact Rat.le_trans u.2 (divHigh v y0 _)

def Band.square (f : Band) : Band :=
  let l := max 0 (max f.lo (-f.hi))
  ⟨roundLo (l*l) quantum,roundHi (f.mag*f.mag) quantum⟩

theorem Band.good.sq (u : f.good x) : f.square.good (Deterministic.sq x) := by
  let i := max 0 (max f.lo (-f.hi))
  have m : read i=max 0 (max (read f.lo) (-read f.hi)) := by
    rw [show i=max 0 (max f.lo (-f.hi)) by rfl,read_max,read_max,read_zero,read_neg]
  have n : read i ≤ max x (-x) := by unfold Band.good at u;grind
  have a : max x (-x) ≤ read f.mag := by have := u.absolute;grind
  have eq : Deterministic.sq x=max x (-x)*max x (-x) := by
    unfold Deterministic.sq;rw [Rat.max_def];split <;> grind
  have y : 0 ≤ read i := by grind
  have z : 0 ≤ max x (-x) := by grind
  have t := Rat.mul_le_mul_of_nonneg_left n y
  have r := Rat.mul_le_mul_of_nonneg_right n z
  have l := Rat.mul_le_mul_of_nonneg_left a z
  have k := Rat.mul_le_mul_of_nonneg_right a (Rat.le_trans z a)
  exact ⟨Rat.le_trans (lower_product i i) (by grind),Rat.le_trans (by grind) (upper_product _ _)⟩

theorem Band.good.across (u : f.good x) (v : g.good y)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (f.hull g).good (p*x+(1-p)*y) := by
  have a := Rat.mul_le_mul_of_nonneg_left
    (show min (read f.lo) (read g.lo) ≤ x by have := u.1;grind) p0
  have b := Rat.mul_le_mul_of_nonneg_left
    (show min (read f.lo) (read g.lo) ≤ y by have := v.1;grind) (show 0 ≤ 1-p by grind)
  have c := Rat.mul_le_mul_of_nonneg_left
    (show x ≤ max (read f.hi) (read g.hi) by have := u.2;grind) p0
  have d := Rat.mul_le_mul_of_nonneg_left
    (show y ≤ max (read f.hi) (read g.hi) by have := v.2;grind) (show 0 ≤ 1-p by grind)
  simp only [Band.good,hull,read_min,read_max]
  grind
end OnlineRTSP.Enclose

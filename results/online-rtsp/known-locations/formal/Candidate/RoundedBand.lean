import Candidate.ScaledBounds
namespace OnlineRTSP.Enclose

structure Band where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

variable {i j l h : Int} {a b c x y u v z p q : Rat}

variable {f g t : Band}


def Band.good (f : Band) (x : Rat) := read f.lo ≤ x ∧ x ≤ read f.hi
def pt (i : Int) : Band := ⟨i,i⟩
def fixed (n d : Int) := pt (n*(quantum/d))
def Band.pos (f : Band) := decide (0 < f.lo)
def Band.negate (f : Band) : Band := ⟨-f.hi,-f.lo⟩
def Band.plus (f g : Band) : Band := ⟨f.lo+g.lo,f.hi+g.hi⟩
def Band.minus (f g : Band) : Band := ⟨f.lo-g.hi,f.hi-g.lo⟩
def Band.hull (f g : Band) : Band := ⟨min f.lo g.lo,max f.hi g.hi⟩
def Band.lowMin (f g : Band) : Band := ⟨min f.lo g.lo,min f.hi g.hi⟩
def Band.up (f : Band) : Band := ⟨max 0 f.lo,max 0 f.hi⟩
def Band.mag (f : Band) := max f.hi (-f.lo)

theorem pt_ok (i : Int) : (pt i).good (read i) := ⟨Rat.le_refl,Rat.le_refl⟩
theorem zero_ok : (pt 0).good 0 := read_zero ▸ pt_ok 0
theorem one_ok : (pt quantum).good 1 := read_unit ▸ pt_ok quantum

theorem fixed_exact {d0 : Int} (m : quantum/d0*d0=quantum) (n : Int) (q : (d0:Rat)≠0) :
    (fixed n d0).good ((n:Rat)/(d0:Rat)) := by
  have x := congrArg (fun y : Int => (y:Rat)) m
  change ((quantum/d0*d0:Int):Rat)=(quantum:Rat) at x
  rw [Rat.intCast_mul,q_cast] at x
  suffices k : read (n*(quantum/d0))=(n:Rat)/(d0:Rat) by
    rw [←k];exact pt_ok _
  have t := congrArg (fun y => (n:Rat)*y) x
  unfold read
  rw [Rat.intCast_mul]
  have a := Rat.mul_inv_cancel _ q
  have z := congrArg (fun y => y*(d0:Rat)⁻¹) t
  have w := congrArg (fun y => ((n:Rat)*((quantum/d0:Int):Rat))*y) a
  rw [Rat.div_def (n:Rat)];grind

theorem Band.good.pos (s : f.good x) (h : f.pos=true) : 0 < x := by
  have k := positive (show 0 < f.lo from of_decide_eq_true h)
  have := s.1;grind

theorem Band.good.ordered (u : f.good x) : f.lo ≤ f.hi :=
  read_mono.mp (Rat.le_trans u.1 u.2)

theorem Band.good.inv (u : f.good x) : f.negate.good (-x) := by
  simp only [Band.good,negate,read_neg];unfold Band.good at u;grind

theorem Band.good.add (u : f.good x) (v : g.good y) : (f.plus g).good (x+y) := by
  simp only [Band.good,plus,read_plus];unfold Band.good at *;grind

theorem Band.good.sub (u : f.good x) (v : g.good y) : (f.minus g).good (x-y) := by
  simp only [Band.good,minus,read_minus];unfold Band.good at *;grind

theorem Band.good.low (u : f.good x) (v : g.good y) : (f.lowMin g).good (min x y) := by
  simp only [Band.good,lowMin,read_min];unfold Band.good at *;grind

theorem Band.good.high (u : f.good x) : f.up.good (Deterministic.positive x) := by
  simp only [Band.good,up,read_max,read_zero,Deterministic.positive];unfold Band.good at u;grind

theorem Band.good.absolute (u : f.good x) : x ≤ read f.mag ∧ -x ≤ read f.mag := by
  rw [mag,read_max,read_neg];unfold Band.good at u;grind

end OnlineRTSP.Enclose

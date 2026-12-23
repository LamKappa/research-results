import Candidate.SweepEntry
import Candidate.ClockPayments
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {rule : Ball V → List V × List V}


def surcharge (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (q : Rat) (rule : Ball V → List V × List V) :=
  sumOn (labelList se t) (firstOver d pool se t o q rule)

def savedAll (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (H : List V) (look r : V → Rat) :=
  sumOn (labelList se t) (clearMass d pool se t o H look r)

def notVisited (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (H : List V) :=
  sumOn (labelList se t) (missMass d pool se t o H)

def firstWork (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o : V) (rule : Ball V → List V × List V) :=
  sumOn (labelList se t) (firstLeft d se t o rule)

def wholeInside (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o : V) (p : List (V × Rat)) :=
  sumOn (labelList se t) (original d se t o p)

theorem internal_cap (h : Geometry d pool o se s t K)
    (clock : Dated d r pool o C p) (near : Near d (backbone d pool se t o) o line) :
    let m := via d o o line
    wholeInside d se t o p ≤ 1+delta C m-overrun (outward d se t o p) m+4*tau*C := by
  have room : wholeInside d se t o p+outward d se t o p ≤ C := by
    rw [wholeInside,original,outward,inside_sum h.assembly.coarse h.assembly.data];exact clock.length
  have := h.closing clock near
  have := Rat.mul_nonneg (Rat.le_of_lt tau_pos) clock.nonneg
  dsimp only [delta,overrun];grind

structure SweepTotals (q A R u v I Y C : Rat) : Prop where
  cap : A+R ≤ 3/2
  gain : (1-3/2*q)*u ≤ A
  total : A+R+q*u/2 ≤ (1-q)*I+q*Y+1/2+6*tau*C+q*v

theorem aggregate (h : Geometry d pool o se s t K)
    (clock : Dated d r pool o C p) (unit : totalPrice d pool se t=1)
    (paid : ∀ a ∈ labelList se t, SweepAccount d pool se s t o H look r q p a (rule a)) :
    SweepTotals q (surcharge d pool se t o q rule) (firstWork d se t o rule)
      (savedAll d pool se t o H look r) (notVisited d pool se t o H)
      (wholeInside d se t o p) (sumOn (labelList se t) (timesDue d se t o H look p)) C := by
  have first := sumOn_mono _ (fun a k => (paid a k).valid)
  have extra := sumOn_mono _ (fun a k => (paid a k).floor)
  have price := sumOn_mono _ (fun a k => (paid a k).cost)
  have limit := premium_cap h clock
  unfold totalPrice at unit
  constructor
  · unfold surcharge firstWork firstOver firstLeft
    rw [sumOn_add,sum_left,unit,Rat.mul_one] at first
    exact first
  · rw [sum_left] at extra
    exact extra
  · simp only [sumOn_add,sum_left,unit,Rat.mul_one] at price
    unfold surcharge firstWork firstOver firstLeft savedAll notVisited wholeInside
    dsimp only
    grind

theorem actual_totals (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (unit : totalPrice d pool se t=1)
    (scan : VisitsSince d o H start look) (nn : 0 ≤ q) (lim : q ≤ 1/5) :
    let rule := groupMoves d pool se s t o H look r q
    SweepTotals q (surcharge d pool se t o q rule) (firstWork d se t o rule)
      (savedAll d pool se t o H look r) (notVisited d pool se t o H)
      (wholeInside d se t o p) (sumOn (labelList se t) (timesDue d se t o H look p)) C :=
  aggregate h clock unit (sweep_entry h full clock scan nn lim)

end OnlineRTSP.Geo

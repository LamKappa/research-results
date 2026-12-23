import Candidate.LateCost
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}

variable {j : Drive.Journal V} {c : Cell}

variable {w : Nat}

def actualLaunch (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (H line : List V) (r : V → Rat) (c : Cell) (j : Drive.Journal V) (J : Nat) :=
  timedLaunch d pool se t o (Drive.done j.2.1) line J
    (ringOrder d pool se s t o H (proportion c.target) r j) c j.1

theorem Planned.equation26 (m : Planned d pool se t o c line path C)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (clock : Dated d r pool o C p)
    (near : Near d (backbone d pool se t o) o line) (small : via d o o line ≤ 45/100)
    (law : AllowedTarget w (via d o o line) c.target)
    (a : Sailed d pool se s t o (firstSites o (proportion c.target) path)
      (proportion c.target) (basis c.target) r j) :
    let H := firstSites o (proportion c.target) path
    let A := actualLaunch d pool se s t o H line r c j J
    FirstTour A (delta C A.x) (errorLimit C) (overrun (outward d se t o p) A.x) := by
  let q := proportion c.target
  let H := firstSites o q path
  let left := ringOrder d pool se s t o H q r j
  let A := actualLaunch d pool se s t o H line r c j J
  let cost := via d o o (secondPass d pool se t o path (Drive.done j.2.1) q J)
  let watch := Drive.reads j
  let u := savedAll d pool se t o H watch r
  let v := notVisited d pool se t o H
  let I := wholeInside d se t o p
  let Y := sumOn (labelList se t) (timesDue d se t o H watch p)
  have rec0 := a.returns h all clock unit near small law.1 law.2.1
  have w0 : A.work=oldSum d se t o left := (rec0.good h all).2.2.2.2.2.2.1
  have b : SweepTotals A.a A.excess A.work u v I Y C := by
    rw [w0];exact a.budget h all clock unit law.1 law.2.1
  exact paid_first_turn (s:=via d o o H) (p:=A) (start:=departure d pool se t o H q (basis c.target))
    (cut:=cost) (z:=via d o o H-cost) clock.nonneg law.1 law.2.1 b
    (internal_cap h clock near) (m.late h all unit clock law a) rfl rfl
    (saved_nonnegative h all H watch r) (m.opportunity h all near law a left)

end OnlineRTSP.Geo

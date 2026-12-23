import Candidate.FirstEquation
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

def firstList (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (c : Cell) (line : List V) (J : Nat) :=
  firstSites o (proportion c.target) (opening d pool se t o c line J)

def firstRun (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (c : Cell) (line : List V) (J : Nat) :=
  startTrip d pool se s t o (firstList d pool se t o c line J)
    (proportion c.target) (basis c.target)

structure OpeningFacts (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (c : Cell) (line : List V) (J : Nat) (r : V → Rat) (C : Rat)
    (p : List (V × Rat)) (H : List V) (j : Drive.Journal V) : Prop where
  actual : Sailed d pool se s t o H (proportion c.target) (basis c.target) r j
  returned : Returned d pool se t o (Drive.done j.2.1) line
    (ringOrder d pool se s t o H (proportion c.target) r j) c j.1
  budget : let A := actualLaunch d pool se s t o H line r c j J
    FirstTour A (delta C A.x) (errorLimit C) (overrun (outward d se t o p) A.x)

theorem Geometry.ran_first (h : Geometry d pool o se s t (2*sparseFactor J))
    (all : ∀ v, v ∈ pool) (unit : totalPrice d pool se t=1)
    (clock : Dated d r pool o C p)
    (near : Near d (backbone d pool se t o) o line) (small : via d o o line ≤ 45/100)
    (law : AllowedTarget w (via d o o line) c.target) :
    OpeningFacts d pool se s t o c line J r C p (firstList d pool se t o c line J)
      (firstRun d pool se s t o c line J r) ∧
    Drive.Online (fun u => (firstRun d pool se s t o c line J u).2.1) := by
  have m := start_plan h all clock unit near small law
  have a := m.sails h all unit law r
  have onLine := start_online h all unit law.1 a.sub (m.timely h all unit law)
  exact ⟨⟨a,a.returns h all clock unit near small law.1 law.2.1,m.equation26 h all unit clock near small law a⟩,
    onLine⟩

theorem OpeningFacts.supported (a : OpeningFacts d pool se s t o c line J r C p H j)
    (h : Geometry d pool o se s t (2*sparseFactor J))
    (all : ∀ v, v ∈ pool) (clock : Dated d r pool o C p)
    (unseen : ∃ z ∈ pool, j.1 < r z) :
    let A := actualLaunch d pool se s t o H line r c j J
    let left := ringOrder d pool se s t o H (proportion c.target) r j
    Supported d pool se s t o (Drive.done j.2.1) A r j.1 left C (2*sparseFactor J)
      (scale_nonnegative J) :=
  a.returned.early h all clock a.actual.valid.later unseen
    (fun _ m => a.actual.valid.released m) a.budget

end OnlineRTSP.Geo

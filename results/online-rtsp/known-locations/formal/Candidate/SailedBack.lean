import Candidate.Sail
import Candidate.UponReturn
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


theorem Sailed.inventory (a : Sailed d pool se s t o H q B r j)
    (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (nn : 0 ≤ q) (hi : q ≤ 1/5) :
    Outstanding d pool se t o (Drive.done j.2.1) (ringOrder d pool se s t o H q r j) := by
  rw [a.real]
  exact final_stock h full nn a.sub r _ (fun b k => (sweep_entry h full clock a.seen nn hi b k).valid)

theorem Sailed.excess (a : Sailed d pool se s t o H q B r j) :
    j.1-(1-B)=surcharge d pool se t o q (obligations d pool se s t o H q r j) := by
  have := a.back;grind

theorem Sailed.date_bound (a : Sailed d pool se s t o H q B r j) : 1-B ≤ j.1 := by
  have pos : 0 ≤ surcharge d pool se t o q (obligations d pool se s t o H q r j) := by
    apply nn_sum;intro v _
    unfold firstOver overTime;grind
  have := a.back;grind

theorem Sailed.budget (a : Sailed d pool se s t o H q B r j)
    (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (unit : totalPrice d pool se t=1)
    (nn : 0 ≤ q) (hi : q ≤ 1/5) :
    SweepTotals q (j.1-(1-B)) (oldSum d se t o (ringOrder d pool se s t o H q r j))
      (savedAll d pool se t o H (Drive.reads j) r) (notVisited d pool se t o H)
      (wholeInside d se t o p) (sumOn (labelList se t) (timesDue d se t o H (Drive.reads j) p)) C := by
  rw [a.excess,ringOrder,kept_sum h.assembly]
  exact actual_totals h full clock unit a.seen nn hi

theorem Sailed.returns (a : Sailed d pool se s t o H (proportion c.target) (basis c.target) r j)
    (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (unit : totalPrice d pool se t=1)
    (near : Near d (backbone d pool se t o) o line) (small : via d o o line ≤ 45/100)
    (nn : 0 ≤ proportion c.target) (hi : proportion c.target ≤ 1/5) :
    Returned d pool se t o (Drive.done j.2.1) line
      (ringOrder d pool se s t o H (proportion c.target) r j) c j.1 :=
  ⟨a.inventory h full clock nn hi,near,unit,small,a.date_bound,
    (a.budget h full clock unit nn hi).cap,nn,hi⟩

end OnlineRTSP.Geo

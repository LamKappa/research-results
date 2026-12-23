import Candidate.JobControl
import Candidate.SweepTotals
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {r' : V → Rat} {f0 : Drive.Stops V}


theorem final_stock (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (sub : H ⊆ backbone d pool se t o) (r look : V → Rat)
    (cap : ∀ a ∈ labelList se t, firstOver d pool se t o q
      (groupMoves d pool se s t o H look r q) a+
      firstLeft d se t o (groupMoves d pool se s t o H look r q) a ≤ 3/2*muAt d pool se t a) :
    Outstanding d pool se t o (processed H (stopAt d pool se s t o q) r look)
      (keptOrders d se t (groupMoves d pool se s t o H look r q)) := by
  constructor
  · intro a k
    rw [kept_center h.assembly k];exact (first_status h all nn sub r look k).1
  · intro a k
    rw [kept_center h.assembly k];exact (first_status h all nn sub r look k).2
  · intro a k
    simp only [oldLength,kept_center h.assembly k]
    apply Rat.le_trans _ (cap a k)
    unfold firstOver firstLeft overTime;dsimp only;grind

theorem kept_sum (h : Pairing d pool se s t o) (rule : Ball V → List V × List V) :
    oldSum d se t o (keptOrders d se t rule)=firstWork d se t o rule := by
  apply sumOn_congr
  intro a m;simp only [oldLength,firstLeft,kept_center h m]

theorem paid_prior (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (sub : H ⊆ backbone d pool se t o) (r look : V → Rat)
    (m : x ∈ processed H (stopAt d pool se s t o q) r look) :
    r x ≤ look (project d se t o x) := by
  obtain ⟨a,b⟩ := (processed_iff h all nn sub r look x).mp m
  exact ((preimage_work h all nn (sub a) r _).2 x b).2

end OnlineRTSP.Geo

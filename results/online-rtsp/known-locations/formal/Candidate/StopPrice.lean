import Candidate.ActualWitness
import Candidate.SelectedTour
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}


def stopSum (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (q : Rat) (H : List V) (look r : V → Rat) :=
  sumOn H (fun x => (stopAt d pool se s t o q r x (look x)).1)

theorem duration_item (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (H : List V) (look r : V → Rat) (a : Ball V) (hit : a ∈ labelList se t) :
    let x := center d se t o a
    let rule := groupMoves d pool se s t o H look r q
    (if x ∈ H then (stopAt d pool se s t o q r x (look x)).1 else 0)+
        3/2*q*missMass d pool se t o H a =
      3/2*q*muAt d pool se t a+firstOver d pool se t o q rule a := by
  have k := (cell_iff.mp (contact_iff.mp (h.assembly.center hit)).1).2
  have p : 0 ≤ muAt d pool se t a := Price.nonnegative all (h.nd.filter _) _
  have := Rat.mul_nonneg nn p
  dsimp only [missMass,firstOver,groupMoves,spareFor]
  by_cases v : center d se t o a ∈ H
  · simp only [v,ite_true,stopAt,k,Option.map_some,Option.getD_some,visitAt,spareFor,
      Rat.mul_zero,Rat.add_zero]
  · simp only [v,ite_false,overTime,via_nil,d.diag]
    grind

theorem stop_costs (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (nd : H.Nodup) (sub : H ⊆ backbone d pool se t o) (unit : totalPrice d pool se t=1)
    (look r : V → Rat) :
    stopSum d pool se s t o q H look r =
      3/2*q*(1-notVisited d pool se t o H)+
      surcharge d pool se t o q (groupMoves d pool se s t o H look r q) := by
  unfold stopSum
  rw [split_by_group h.assembly nd sub _ (by intro x _ eq;simp [stopAt,eq])]
  have pay := sumOn_congr _ (duration_item h all nn H look r)
  rw [sumOn_add,sumOn_add,sum_left,sum_left] at pay
  unfold totalPrice at unit
  rw [unit] at pay
  unfold notVisited surcharge;grind

theorem omitted_total (h : Geometry d pool o se s t K) (path : List V) :
    Route.omitted (backbone d pool se t o) o (face d pool se t) path =
      notVisited d pool se t o (o::path) := by
  have nd : (backbone d pool se t o).Nodup := h.nd.filter _
  rw [Route.omitted,split_by_group h.assembly nd (fun _ e => e) _
    (by intro x _ e;simp [face,e])]
  apply sumOn_congr
  intro a hit
  simp only [missMass,h.assembly.on_back hit,h.assembly.center_face hit,ite_true]

theorem miss_bounds (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (unit : totalPrice d pool se t=1) (H : List V) :
    0 ≤ notVisited d pool se t o H ∧ notVisited d pool se t o H ≤ 1 := by
  have b (a : Ball V) : 0 ≤ muAt d pool se t a := Price.nonnegative all (h.nd.filter _) d
  unfold notVisited
  constructor
  · apply nn_sum
    intro a _;unfold missMass;split
    · exact Rat.le_refl
    · exact b _
  · rw [←unit]
    apply sumOn_mono
    intro a _;unfold missMass;split
    · exact b _
    · exact Rat.le_refl

theorem saved_nonnegative (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (H : List V) (look r : V → Rat) : 0 ≤ savedAll d pool se t o H look r := by
  apply nn_sum
  intro a _
  have v : 0 ≤ muAt d pool se t a := Price.nonnegative all (h.nd.filter _) _
  dsimp only [clearMass];split <;> grind

end OnlineRTSP.Geo

import Candidate.FirstChoice
import Candidate.ObserveAt
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {rule : Ball V → List V × List V}


def groupMoves (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (H : List V) (look r : V → Rat) (q : Rat) (a : Ball V) :=
  let c := center d se t o a
  if c ∈ H then playFirst d pool se s t o a r (look c) q
    else ([],firstRing d pool se t o a)

def firstOver (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (q : Rat) (rule : Ball V → List V × List V) (a : Ball V) :=
  overTime d (center d se t o a) (spareFor d pool se t a q) (rule a).1

def firstLeft (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o : V) (rule : Ball V → List V × List V) (a : Ball V) :=
  let c := center d se t o a
  via d c c (rule a).2

def clearMass (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (H : List V) (look r : V → Rat) (a : Ball V) :=
  let x := center d se t o a
  if x ∈ H then (if readyNow d pool se t a r (look x) then muAt d pool se t a else 0) else 0

def missMass (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (H : List V) (a : Ball V) :=
  if center d se t o a ∈ H then 0 else muAt d pool se t a

structure SweepAccount (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (H : List V) (look r : V → Rat) (q : Rat)
    (p : List (V × Rat)) (a : Ball V) (v : List V × List V) : Prop where
  acts : Excursion.Duties (firstRing d pool se t o a) (laterThan r (look (center d se t o a))) v
  valid : overTime d (center d se t o a) (spareFor d pool se t a q) v.1+
    via d (center d se t o a) (center d se t o a) v.2 ≤ 3/2*muAt d pool se t a
  floor : (1-3/2*q)*clearMass d pool se t o H look r a ≤
    overTime d (center d se t o a) (spareFor d pool se t a q) v.1
  cost : overTime d (center d se t o a) (spareFor d pool se t a q) v.1+
      via d (center d se t o a) (center d se t o a) v.2+
      (q/2)*clearMass d pool se t o H look r a ≤
      (1-q)*original d se t o p a+q*timesDue d se t o H look p a+
        (1/2)*muAt d pool se t a+premium d pool se s t o p a+q*missMass d pool se t o H a

theorem omitted_cap {μ L E : Rat} (extra : 0 ≤ E) (price : μ ≤ L+E)
    (pos : 0 ≤ q) (lim : q ≤ 1/5) :
    3/2*μ ≤ (1-q)*L+(1/2)*μ+E+q*μ := by
  have := Rat.mul_nonneg pos extra
  have := Rat.mul_le_mul_of_nonneg_left price (by grind : 0 ≤ 1-q)
  grind

theorem sweep_entry (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (scan : VisitsSince d o H start look)
    (nn : 0 ≤ q) (lim : q ≤ 1/5) (a : Ball V) (hit : a ∈ labelList se t) :
    SweepAccount d pool se s t o H look r q p a (groupMoves d pool se s t o H look r q a) := by
  let c := center d se t o a
  by_cases k : c ∈ H
  · have law := play_one h all clock (scan.valid k) hit nn lim
    obtain ⟨v,z,f,y,_⟩ := law
    change center d se t o a ∈ H at k
    simp only [groupMoves,k,ite_true]
    refine ⟨v,z,?_,?_⟩
    · simp only [clearMass,k,ite_true];exact f
    · simp only [clearMass,k,ite_true,missMass,timesDue,Rat.mul_zero,Rat.add_zero]
      unfold chargeTarget at y
      unfold spareFor
      unfold c at y;grind
  · change center d se t o a ∉ H at k
    simp only [groupMoves,k,ite_false]
    have μ : 0 ≤ muAt d pool se t a := Price.nonnegative all (h.nd.filter _) _
    have low := Rat.mul_nonneg nn μ
    have zero : overTime d (center d se t o a) (spareFor d pool se t a q) []=0 := by
      rw [overTime,via_nil,d.diag,spareFor];grind
    have price := (ring_valid h all hit).2.2.2.2.2
    have goal := omitted_cap (premium_nn d pool se s t o p a) (premium_floor h all clock hit) nn lim
    refine ⟨wait_legal ..,?_,?_,?_⟩
    · rw [zero,Rat.zero_add];exact price
    · simp only [clearMass,k,ite_false,Rat.mul_zero,zero];exact Rat.le_refl
    · simp only [clearMass,k,ite_false,zero,timesDue,missMass,Rat.mul_zero,Rat.add_zero,Rat.zero_add]
      exact Rat.le_trans price goal
end OnlineRTSP.Geo

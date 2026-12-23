import Candidate.TurnChoice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}


theorem charge_partition (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (a : Ball V) (p : List (V × Rat)) (time : Rat) :
    internalUse d se s t o (timelyEdges o p time) a+
      internalUse d se s t o (lateEdges o p time) a =
    original d se t o p a+crossFees d se s t o (moves o (roadList o p)) a := by
  rw [original,←internal_identity,edge_cut,internalUse,internalUse,internalUse,
    List.flatMap_append,sum_append]

theorem internal_weight (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (a : Ball V) (p : List (V × Rat)) (time : Rat) (nn : 0 ≤ q) (hi : q ≤ 1)
    (e : familyCost d F ≤ internalUse d se s t o (timelyEdges o p time) a+E) (n : 0 ≤ E)
    (r : familyCost d G ≤ internalUse d se s t o (lateEdges o p time) a) :
    (1-q)*familyCost d F+familyCost d G ≤ (1-q)*original d se t o p a+
      q*younger d se t o p time a+crossFees d se s t o (moves o (roadList o p)) a+E := by
  have k := charge_partition d se s t o a p time
  have s0 := Rat.mul_le_mul_of_nonneg_left e (show 0 ≤ 1-q by grind)
  have x := Rat.mul_nonneg nn n
  have y : 0 ≤ crossFees d se s t o (timelyEdges o p time) a := nn_sum (fun _ _ => repair_positive ..)
  have u := Rat.mul_nonneg nn y
  rw [internal_identity,internal_identity] at k
  rw [internal_identity] at s0 r
  have a0 : original d se t o p a =
      areaI d se t (timelyEdges o p time) a+areaI d se t (lateEdges o p time) a := by
    rw [original,edge_cut,areaI,sum_append];rfl
  rw [a0,younger];grind

theorem eligible_at (h : Geometry d pool o se s t K) (hit : a ∈ labelList se t)
    (jobs : need.Nodup) (sub : need ⊆ cell d pool se t a) (apart : center d se t o a ∉ need) :
    Eligible (cell d pool se t a) need (contacts d pool se s t o a) (center d se t o a) :=
  ⟨h.nd.filter _,jobs,(h.nd.filter _).filter _,h.assembly.center hit,apart,
    fun _ m => (contact_iff.mp m).1,sub⟩

def chargeTarget (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (p : List (V × Rat)) (time : Rat) (a : Ball V) (q : Rat) :=
  (1-q)*original d se t o p a+q*younger d se t o p time a+
    muAt d pool se t a/2+premium d pool se s t o p a

def choiceAt (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (a : Ball V) (r : V → Rat) (time : Rat) (need : List V) (q B : Rat) :=
  turnChoice d pool (cell d pool se t a) need (contacts d pool se s t o a)
    (center d se t o a) (laterThan r time) q B

theorem Geometry.trial (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (hit : a ∈ labelList se t)
    (jobs : need.Nodup) (sub : need ⊆ cell d pool se t a) (apart : center d se t o a ∉ need)
    (nn : 0 ≤ q) (hi : q ≤ 1) (live : 0 < via d (center d se t o a) (center d se t o a) need)
    (allow : via d (center d se t o a) (center d se t o a) need*q ≤ B) :
    let z := choiceAt d pool se s t o a r time need q B
    Excursion.Duties need (laterThan r time) z ∧
    Excursion.outlay d (center d se t o a) B z ≤ chargeTarget d pool se s t o p time a q := by
  have ready := eligible_at h hit jobs sub apart
  obtain ⟨F,G,e,u,v⟩ := divide_service h.assembly full clock pos hit sub
  have budget := internal_weight d se s t o a p time nn hi u (diameter_nonneg ..) v
  have bound := mean_trial ready full h.nd nn hi live allow e
  refine ⟨best_actual ready full h.nd nn allow _,Rat.le_trans bound ?_⟩
  have z := link_positive d pool se s t o a
  unfold chargeTarget muAt premium allowance
  unfold linkPrice at *
  grind

end OnlineRTSP.Geo

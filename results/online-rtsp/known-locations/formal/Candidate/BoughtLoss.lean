import Candidate.ArcProgram
import Candidate.CollectPrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}


def trialLoss (d : Space V) (x : V) (need : List V) (q : Rat) (w : List V × List V) :=
  let L := via d x x need
  Excursion.outlay d x (L*q) w-(1-q)*L

def bought (d : Space V) (pool vs need fixed : List V) (x : V)
    (pending : V → Bool) (q : Rat) :=
  let L := via d x x need
  let choice := turnChoice d pool vs need fixed x pending q (L*q)
  if L=0 then ([],need) else
    if trialLoss d x need q choice ≤ q*L then choice else ([],need)

omit [DecidableEq V] in
theorem wait_legal (need : List V) (pending : V → Bool) :
    Excursion.Duties need pending ([],need) := ⟨.refl _,by simp⟩

omit [DecidableEq V] in
theorem wait_loss (d : Space V) (x : V) (need : List V) (nn : 0 ≤ q) :
    trialLoss d x need q ([],need)=q*via d x x need := by
  have := Rat.mul_nonneg (Route.via_pos d x x need) nn
  simp only [trialLoss,Excursion.outlay,via_nil,d.diag];grind

theorem bought_legal (ready : Eligible vs need fixed x) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (nn : 0 ≤ q) (pending : V → Bool) (d : Space V) :
    let res := bought d pool vs need fixed x pending q
    Excursion.Duties need pending res ∧ trialLoss d x need q res ≤ q*via d x x need := by
  have no : trialLoss d x need q ([],need) ≤ q*via d x x need := by
    rw [wait_loss _ _ _ nn];exact Rat.le_refl
  dsimp only [bought]
  split
  · exact ⟨wait_legal ..,no⟩
  · split
    · exact ⟨best_actual ready all nd nn Rat.le_refl _,by assumption⟩
    · exact ⟨wait_legal ..,no⟩

theorem bought_le (pool vs fixed : List V) (pending : V → Bool) (nn : 0 ≤ q)
    (live : 0 < via d x x need) :
    trialLoss d x need q (bought d pool vs need fixed x pending q) ≤
      trialLoss d x need q (turnChoice d pool vs need fixed x pending q (via d x x need*q)) := by
  dsimp only [bought];rw [ite_eq_right (Rat.ne_of_gt live)]
  split
  · exact Rat.le_refl
  · rw [wait_loss _ _ _ nn];grind

def action (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (a : Ball V) (r : V → Rat) (time : Rat) (need : List V) (q : Rat) :=
  bought d pool (cell d pool se t a) need (contacts d pool se s t o a)
    (center d se t o a) (laterThan r time) q

def lossAt (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (a : Ball V) (r : V → Rat) (time : Rat) (need : List V) (q : Rat) :=
  trialLoss d (center d se t o a) need q (action d pool se s t o a r time need q)

theorem Geometry.buy (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (hit : a ∈ labelList se t)
    (jobs : need.Nodup) (sub : need ⊆ cell d pool se t a) (apart : center d se t o a ∉ need)
    (nn : 0 ≤ q) (hi : q ≤ 1) :
    let x := center d se t o a
    let b := lossAt d pool se s t o a r time need q
    Excursion.Duties need (laterThan r time) (action d pool se s t o a r time need q) ∧
    b ≤ q*via d x x need ∧ b+(1-q)*via d x x need ≤ chargeTarget d pool se s t o p time a q := by
  let c := center d se t o a
  have ⟨v,t0⟩ := bought_legal (eligible_at h hit jobs sub apart) full h.nd nn (laterThan r time) d
  refine ⟨v,t0,?_⟩
  by_cases live : 0 < via d c c need
  · have get := (h.trial full clock pos hit jobs sub apart nn hi live Rat.le_refl).2
    have step := bought_le pool (cell d pool se t a) (contacts d pool se s t o a)
      (laterThan r time) nn live
    refine Rat.le_trans (Rat.add_le_add_right.mpr step) (Rat.le_trans ?_ get)
    unfold choiceAt trialLoss;grind
  · have y := Route.via_pos d c c need
    have e : via d c c need=0 := by grind
    have m : 0 ≤ original d se t o p a := nn_sum (fun _ _ => internal_positive ..)
    have n : 0 ≤ younger d se t o p time a := nn_sum (fun _ _ => internal_positive ..)
    have := Rat.mul_nonneg (show 0 ≤ 1-q by grind) m
    have := Rat.mul_nonneg nn n
    have val : 0 ≤ muAt d pool se t a := Price.nonnegative full (h.nd.filter _) _
    have := premium_nn d pool se s t o p a
    refine Rat.le_trans (Rat.add_le_add_right.mpr t0) ?_
    change q*via d c c need+(1-q)*via d c c need ≤ _
    rw [e,Rat.mul_zero,Rat.mul_zero];unfold chargeTarget;grind

end OnlineRTSP.Geo

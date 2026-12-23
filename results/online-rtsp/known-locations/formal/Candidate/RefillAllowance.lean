import Candidate.EndsRefill
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {front back : Rat} {plan : List V × List V}

def cheaper (q : Rat) := decide (1/2 < q)
def rate (q : Rat) := min (2*q) (q+1/2)
def gap (R B : Rat) := max 0 (R-B)
def saving (q B W : Rat) := max 0 (q*B-rate q*min W B)

theorem minimum (q : Rat) : factor (cheaper q) q=rate q := by
  unfold rate cheaper factor
  simp only [decide_eq_true_eq];split <;> grind

theorem bounds (nn : 0 ≤ q) (lim : q ≤ 1) :
    0 ≤ rate q ∧ q ≤ rate q ∧ rate q ≤ 2 := by
  rw [←minimum]
  obtain ⟨a,b,c⟩ := charge_floor nn (cheaper q)
  exact ⟨a,b,c lim⟩

theorem loss_split {W c D F : Rat}
    (a : 0 ≤ q) (b : q ≤ 1) (c0 : 0 ≤ c) (c2 : c ≤ 2) (p : 0 ≤ D)
    (pos : 0 ≤ F) (room : R ≤ B+F) (price : W ≤ R)
    (first : front ≤ R*q+2*D) (last : back ≤ (1-q)*R+c*W+2*D) :
    gap front (q*B) ≤ q*F+2*D ∧
      back ≤ (1-q)*B+c*W+(1-q)*F+2*D ∧
      gap front (q*B)+back ≤ B-q*B+c*min W B+4*D+3*F := by
  have lo := Rat.mul_le_mul_of_nonneg_left room a
  have hi := Rat.mul_le_mul_of_nonneg_left room (show 0 ≤ 1-q by grind)
  have nn := Rat.mul_nonneg a pos
  have excess := Rat.mul_le_mul_of_nonneg_left (show W ≤ min W B+F by grind) c0
  have lim := Rat.mul_le_mul_of_nonneg_right c2 pos
  unfold gap;grind

theorem Split.excess (p : Split d o pool vs live left kind q plan)
    (u : Rest o pool live left) (a : 0 ≤ q) (b : q ≤ 1) (B : Rat) :
    let F := gap (via d o o left) B
    let W := Price.mu pool live d
    let E := Geo.diameter d vs
    gap (via d o o plan.1) (q*B) ≤ q*F+2*E ∧
    via d o o plan.2 ≤ (1-q)*B+factor kind q*W+(1-q)*F+2*E ∧
    Excursion.outlay d o (q*B) plan ≤ B-q*B+factor kind q*min W B+4*E+3*F := by
  obtain ⟨nn,_,cap⟩ := charge_floor a kind
  exact loss_split a b nn (cap b) (Geo.diameter_nonneg ..)
    (F:=gap (via d o o left) B) (by unfold gap;grind) (by unfold gap;grind)
    (limited_cost u d) p.cost p.reserve

theorem saving_bounds {W : Rat} (nn : 0 ≤ q) (lim : q ≤ 1) (p : 0 ≤ B) (w : 0 ≤ W) :
    0 ≤ saving q B W ∧ saving q B W ≤ q*B ∧ q*B ≤ B := by
  have c := (bounds nn lim).1
  have fixed := Rat.mul_nonneg c (show 0 ≤ min W B by grind)
  have a := Rat.mul_nonneg nn p
  have b := Rat.mul_le_mul_of_nonneg_right lim p
  unfold saving;grind

theorem saved_positive {W : Rat} (nn : 0 ≤ q) (lim : q ≤ 1) (p : 0 ≤ B)
    (gain : 0 < saving q B W) : W ≤ B ∧ saving q B W=q*B-rate q*W := by
  have v := Rat.mul_le_mul_of_nonneg_right (bounds nn lim).2.1 p
  by_cases e : W ≤ B
  · have u : min W B=W := by grind
    unfold saving at gain ⊢;rw [u] at gain ⊢;grind
  · have u : min W B=B := by grind
    unfold saving at gain;rw [u] at gain;grind

theorem saving_full {W : Rat} (nn : 0 ≤ q) (lim : q ≤ 1) (p : 0 < B) (w : 0 ≤ W)
    (eq : saving q B W=B) : q=1 ∧ W=0 := by
  obtain ⟨_,a,b⟩ := saving_bounds nn lim (Rat.le_of_lt p) w
  have k : 1 ≤ q := Rat.le_of_mul_le_mul_right (by rw [Rat.one_mul];grind) p
  have t := (saved_positive nn lim (Rat.le_of_lt p) (W:=W) (by grind)).2
  have e : q=1 := Rat.le_antisymm lim k
  rw [e,show rate 1=3/2 by decide +kernel] at t;grind

end OnlineRTSP.Refill

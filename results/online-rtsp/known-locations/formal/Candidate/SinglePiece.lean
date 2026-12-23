import Candidate.PlayRefill
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}


def round (d : Space V) (pool : List V) (o : V) (left : List V)
    (q B : Rat) (r : V → Rat) (time : Rat) :=
  perform d o time (q*B) (fixedPlan d pool o left false q r time)

theorem reserve_over {front after P M V0 E : Rat}
    (_a : 0 ≤ q) (b : q ≤ 1) (p : 0 ≤ E) (pos : 0 ≤ F) (diff : M ≤ V0)
    (first : front ≤ q*F+2*E) (last : after ≤ (1-q)*P+V0+(1-q)*F+2*E) :
    front+gap after ((1-q)*P+M) ≤ F+(V0-M)+4*E := by
  have := Rat.mul_le_mul_of_nonneg_right b pos
  unfold gap;grind

theorem Standing.block (h : Standing pool vs left o) (d : Space V) (nn : 0 ≤ q) (lim : q ≤ 1)
    (_b : 0 ≤ B) (r : V → Rat) (time : Rat) :
    let u := round d pool o left q B r time
    let W := quote d pool o left r time
    let F := gap (via d o o left) B
    Closed d o left r time u ∧ time+q*B ≤ u.1 ∧
    (∀ M ≤ 2*q*W, u.1-(time+q*B)+gap (via d o o u.2.2) ((1-q)*B+M) ≤
      F+(2*q*W-M)+4*Geo.diameter d vs) := by
  have chosen := h.turn d false nn lim r time
  obtain ⟨one,two,_⟩ := chosen.excess (h.survey r time) nn lim B
  refine ⟨play d o _ (chosen.authorized h.full),?_,?_⟩
  · dsimp only [round,perform,gap];grind
  · intro M le
    have t := reserve_over nn lim (Geo.diameter_nonneg d vs)
      (show 0 ≤ gap (via d o o left) B by unfold gap;grind) le one two
    dsimp only [round,perform]
    rw [show ∀ a b c : Rat, a+b+c-(a+b)=c from by intros;grind]
    exact t

theorem Standing.micro (h : Standing pool vs left o) (d : Space V)
    (nn : 0 ≤ q) (lim : q ≤ 1) (b : 0 ≤ B) (r : V → Rat) (time : Rat) :
    let u := round d pool o left q B r time
    let charge := 2*q*quote d pool o left r time
    let F := gap (via d o o left) B
    Closed d o left r time u ∧ time+q*B ≤ u.1 ∧
    u.1-(time+q*B)+gap (via d o o u.2.2) ((1-q)*B) ≤ F+charge+4*Geo.diameter d vs := by
  obtain ⟨a,x,c⟩ := h.block d nn lim b r time
  have z := c 0 (Rat.mul_nonneg (show 0 ≤ 2*q by grind) (h.measured d r time).1)
  rw [Rat.add_zero] at z
  refine ⟨a,x,?_⟩
  exact Rat.le_trans z (by grind)

theorem Standing.first_micro (h : Standing pool vs left o) (d : Space V)
    (nn : 0 ≤ q) (lim : q ≤ 1) (b : 0 ≤ B) (r : V → Rat) (time : Rat) :
    let u := round d pool o left q B r time
    let W := quote d pool o left r time
    let F := gap (via d o o left) B
    u.1-(time+q*B)+gap (via d o o u.2.2) ((1-q)*B+2*q*min W B) ≤
      3*F+4*Geo.diameter d vs := by
  let W := quote d pool o left r time
  let F := gap (via d o o left) B
  have cost := (h.measured d r time).2
  have w : W ≤ min W B+F := by unfold W F gap;grind
  have a := Rat.mul_le_mul_of_nonneg_left w (show 0 ≤ 2*q by grind)
  have b0 := Rat.mul_le_mul_of_nonneg_right lim (show 0 ≤ F by unfold F gap;grind)
  have lim0 := Rat.mul_le_mul_of_nonneg_left (show min W B ≤ W by grind) (show 0 ≤ 2*q by grind)
  refine Rat.le_trans ((h.block d nn lim b r time).2.2 _ lim0) ?_
  unfold W F at *;grind

end OnlineRTSP.Refill

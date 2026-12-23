import Candidate.SurveyRing
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}


def stay (d : Space V) (pool : List V) (o : V) (left : List V)
    (q B : Rat) (r : V → Rat) (time : Rat) :=
  let W := quote d pool o left r time
  if 0 < saving q B W then fixedPlan d pool o left (cheaper q) q r time else ([],left)

structure Continued (d : Space V) (_pool vs left : List V) (o : V) (r : V → Rat)
    (time q B W : Rat) (act : List V × List V) : Prop where
  legal : Excursion.Duties left (Geo.laterThan r time) act
  current : gap (via d o o act.1) (q*B) ≤ q * gap (via d o o left) B + 2*Geo.diameter d vs
  next : gap (via d o o act.2) (B-saving q B W) + gap (via d o o act.1) (q*B) ≤
    gap (via d o o left) B+4*Geo.diameter d vs

theorem Standing.waitOrWork (h : Standing pool vs left o) (d : Space V)
    (nn : 0 ≤ q) (lim : q ≤ 1) (b : 0 ≤ B) (r : V → Rat) (time : Rat) :
    Continued d pool vs left o r time q B (quote d pool o left r time)
      (stay d pool o left q B r time) := by
  let W := quote d pool o left r time
  let F := gap (via d o o left) B
  let D := Geo.diameter d vs
  have u : 0 ≤ F := by unfold F gap;grind
  have v : 0 ≤ D := Geo.diameter_nonneg ..
  have n : 0 ≤ W := (h.measured d r time).1
  have product := Rat.mul_nonneg nn b
  have g := Rat.mul_nonneg nn u
  unfold stay
  dsimp only
  split
  · rename_i gain
    let p := fixedPlan d pool o left (cheaper q) q r time
    have k := h.turn d (cheaper q) nn lim r time
    obtain ⟨a,m,_⟩ := k.excess (h.survey r time) nn lim B
    have part := (saved_positive nn lim b gain).2
    rw [minimum] at m
    refine ⟨k.authorized h.full,a,?_⟩
    have z := Rat.mul_nonneg (show 0 ≤ 1-q by grind) u
    change gap (via d o o p.1) (q*B) ≤ q*F+2*D at a
    change via d o o p.2 ≤ (1-q)*B+rate q*W+(1-q)*F+2*D at m
    change gap (via d o o p.2) (B-saving q B W)+gap (via d o o p.1) (q*B) ≤ F+4*D
    rw [part]
    unfold gap at a ⊢;grind
  · rename_i no
    have e := (saving_bounds nn lim b n).1
    have z : saving q B W=0 := by change ¬0<saving q B W at no;grind
    refine ⟨Geo.wait_legal ..,?_,?_⟩
    · change gap (via d o o []) (q*B) ≤ q*F+2*D
      rw [via_nil,d.diag];unfold gap;grind
    · change gap (via d o o left) (B-saving q B W)+gap (via d o o []) (q*B) ≤ F+4*D
      rw [via_nil,d.diag,z];unfold F gap;grind

theorem leave_bound (h : Standing pool vs left o) (d : Space V)
    (nn : 0 ≤ q) (lim : q ≤ 1) (B : Rat) (r : V → Rat) (time : Rat) :
    let W := quote d pool o left r time
    let p := fixedPlan d pool o left (cheaper q) q r time
    Excursion.Duties left (Geo.laterThan r time) p ∧
    Excursion.outlay d o (q*B) p ≤ B-q*B+rate q*min W B+
      4*Geo.diameter d vs+3*gap (via d o o left) B := by
  have k := h.turn d (cheaper q) nn lim r time
  have price := (k.excess (h.survey r time) nn lim B).2.2
  rw [minimum] at price
  exact ⟨k.authorized h.full,price⟩

end OnlineRTSP.Refill

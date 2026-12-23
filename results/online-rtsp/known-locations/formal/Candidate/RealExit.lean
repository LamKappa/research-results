import Candidate.RealCredit
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}

variable {H M t : Rat} {flag : Bool} {v : Tour V}


theorem first_payment (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (r : V → Rat) (time : Rat) :
    Committed d pool vs o left r time B q a M t (depart d pool o left q a B r time) := by
  by_cases e : a=0
  · subst a;exact direct_commit h d k _ _
  · exact staged_commit h d k e _ _

theorem Committed.honored (p : Committed d pool vs o left r time B q a M t v) :
    Committed d pool vs o left r time B q a M t (rollOut d o r v) := by
  obtain ⟨z,w,b,_⟩ := p.executed.settle
  refine ⟨z,Rat.le_trans p.duration w,?_,?_,p.claim⟩
  · intro c m
    obtain ⟨u,p1,s,eq⟩ := p.actual c m
    exact ⟨u,p1,Rat.le_trans s w,eq⟩
  · have := p.bound
    dsimp only [rollOut];grind

theorem honor (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (r : V → Rat) (time : Rat) :
    Committed d pool vs o left r time B q a M t (run d pool o left q a B r time) :=
  (first_payment h d k r time).honored

theorem no_delay (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (r : V → Rat) (time : Rat) :
    let p := run d pool o left q a B r time
    p.1.2.2 ≠ [] → ∃ x ∈ left, time < r x ∧
      ∀ c ∈ p.2, c.2.1 < r x := by
  have a := first_payment h d k r time
  intro v g
  obtain ⟨x,m,u⟩ := a.executed.settle.2.2.2 g
  refine ⟨x,a.executed.2.subset (List.mem_append_right _ m),?_,?_⟩
  · have := a.executed.1.later;grind
  · intro c m;have := (a.actual c m).2.2.1;grind

theorem same_depart (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (seen : Drive.See r r' elapsed) (time : Rat) :
    Consistent elapsed (depart d pool o left q a B r time) (depart d pool o left q a B r' time) := by
  by_cases z : a=0
  · by_cases ready : time ≤ elapsed
    · unfold depart;rw [ite_eq_left z,ite_eq_left z,plan_same (seen.earlier ready)]
      exact ⟨rfl,fun _ => rfl⟩
    · exact out_of_time (first_payment h d k r time).executed (first_payment h d k r' time).executed ready
  · have u : a ≤ 1 := Rat.le_trans k.available k.total
    have v := k.later
    unfold depart;rw [ite_eq_right z,ite_eq_right z]
    exact staged_known (e0:=a/64) (m:=32) h d k.base (by grind) (by grind) (k.fits z) k.maxQ seen time

theorem run_known (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (seen : Drive.See r r' elapsed) (time : Rat) :
    Consistent elapsed (run d pool o left q a B r time) (run d pool o left q a B r' time) :=
  same_finish seen (same_depart h d k seen time) (same_depart h d k seen.reverse time)
    (first_payment h d k r time).executed (first_payment h d k r' time).executed

end OnlineRTSP.Refill

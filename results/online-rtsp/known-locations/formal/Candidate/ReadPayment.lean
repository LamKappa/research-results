import Candidate.PaymentLedger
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

variable {now : Rat}

def Agrees (now : Rat) (x y : Payment V) :=
  Drive.throughTime now x.1.1.2.1=Drive.throughTime now y.1.1.2.1 ∧
    (x.1.1.1 ≤ now → x=y)

theorem account_known (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (seen : Drive.See r r' now) (time H : Rat) (retain : Bool) :
    Agrees now (follow d pool o left retain q a B H r time) (follow d pool o left retain q a B H r' time) := by
  by_cases begun : time ≤ now
  · have start := seen.earlier begun
    obtain ⟨e,f⟩ := run_known h d k seen time
    cases retain with
    | false =>
      simp only [follow,Bool.false_eq_true,ite_false]
      refine ⟨e,?_⟩
      intro until0
      rw [f until0,quoted_same start]
    | true =>
      simp only [follow,ite_true,stay_same start,quoted_same start]
      exact ⟨rfl,fun _ => rfl⟩
  · have g := (payment h d k r time H retain).real.1
    have b := (payment h d k r' time H retain).real.1
    have l : now<time := by grind
    exact ⟨(g.future l).trans (b.future l).symm,fun p => False.elim (begun (Rat.le_trans g.later p))⟩

theorem depleted (h : Standing pool vs left o) (d : Space V)
    (strict : ∀ x y, d.d x y=0 → x=y) (k : OfferOK B q a M t)
    (r : V → Rat) (time H : Rat)
    (finished : (follow d pool o left true q a B H r time).2.1=B) :
    (follow d pool o left true q a B H r time).1.1.2.2=[] := by
  let U := inspect pool o left r time
  have u : Rest o pool U left := h.survey _ _
  change saving q B (quote d pool o left r time)=B at finished
  have pair := saving_full k.before k.maxQ k.base (h.measured d r time).1 finished
  obtain ⟨ord,_,cost,_⟩ := Price.prices_for_tour h.full h.distinct u.unique u.center d
  have gone : U.erase o=[] := by
    apply Classical.byContradiction;intro no
    obtain ⟨x,l,e⟩ := List.exists_cons_of_ne_nil no
    have m : x ∈ U.erase o := by rw [e];exact .head _
    have different := (u.unique.mem_erase_iff.mp m).1
    have v := ord.symm.subset m
    have step := Network.distance_bound d x
      (show x ∈ o::(Stored.travel pool U o d++[o]) from .tail _ (List.mem_append_left _ v))
    rw [Route.via_endpoint] at step
    have z : Price.mu pool U d=0 := pair.2
    change d.d o x+d.d x o ≤ via d o o (Stored.travel pool U o d) at step
    have p := d.pos x o;have := d.pos o x
    exact different (strict _ _ (by grind))
  rw [gone] at ord
  have none0 := List.length_eq_zero_iff.mp (ord.length_eq.trans rfl)
  change (stay d pool o left q B r time).2=[]
  have gain : 0 < saving q B (quote d pool o left r time) := by rw [finished];exact k.base
  unfold stay;dsimp only
  rw [ite_eq_left gain,fixedPlan,offer]
  have yes := pair.1
  rw [ite_eq_right (show q≠0 by grind),ite_eq_left yes]
  exact none0

end OnlineRTSP.Refill

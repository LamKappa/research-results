import Candidate.PaidRead
namespace OnlineRTSP.Deterministic
variable {Route : Type} {p : Launch} {z : Proposal Route} {delay : Rat} {r : Request}
    {o : List Nat} {c : Halves} {cash : Cash} {a : Action} {record : Record16}

theorem started_reject (e : ActionWitness r o record cash c)
    (chosen : stationPlan r o record cash c=some a) (out : a.stop ≠ none) :
    passes record (plainTest record)≠true := by
  obtain ⟨v,w,b,l,_,actual,_,_,head,n,_⟩ := e
  obtain rfl := Option.some.inj (actual.symm.trans chosen)
  have pre : none∈b := by
    cases b with
    | nil => exact False.elim (out (List.cons.inj head).1.symm)
    | cons h b =>
      rw [List.cons_append] at head
      exact List.mem_cons.mpr (.inl (List.cons.inj head).1)
  exact (trial_empty.mp (n none pre)) .direct (.head _) rfl

theorem onroad_funded (h : p.Legal) (v : z.Legal) (q : Payable p z delay)
    (lo : 34/100≤p.B) (e : ActionWitness r o (HeadRule.status p z delay) cash c)
    (chosen : stationPlan r o (HeadRule.status p z delay) cash c=some a) (out : a.stop ≠ none) :
    0<free p z delay :=
  (rejection_small h v q lo (reject_record p z delay (started_reject e chosen out))).1

end OnlineRTSP.Deterministic


import Candidate.StartCase
namespace OnlineRTSP.Deterministic.StartCase
open Network Geo
variable {J : Nat} (p : StartCase J) {r r' : Calendar p.n} {t : Rat}

theorem same_ready (same : SameUntil r r' t) (back : (p.trip r).1 ≤ t) :
    p.ready r=p.ready r' := by
  have eq := (p.history same back).1
  have e := Drive.observance same
  rw [Bool.eq_iff_iff,ready_all,ready_all,←eq]
  simp only [fun z => e z _ back]

theorem before_end (p : StartCase J) {r : Calendar p.n} {t : Rat}
    (h : t<(p.trip r).1) :
    Drive.throughTime t (p.segment r)=Drive.throughTime t (p.trip r).2.1 := by
  apply Drive.through_ignore
  split
  · exact (Drive.end_runs ..).future h
  · rfl

theorem prelude_same (same : SameUntil r r' t) :
    Drive.throughTime t (p.segment r)=Drive.throughTime t (p.segment r') := by
  by_cases b : (p.trip r).1 ≤ t
  · have e := p.same_ready same b
    cases z : p.ready r with
    | true =>
      have seen := Drive.observance same
      have u : r=r' := by
        funext x
        exact seen.equal (Rat.le_trans ((p.ready_all r).mp z (some x)) b)
      rw [u]
    | false =>
      have z' := e.symm.trans z
      simp only [segment,z,z',Bool.false_eq_true,ite_false,List.append_nil,(p.history same b).1]
  · have a : t < (p.trip r).1 := by grind
    have c : t < (p.trip r').1 := by
      apply Classical.byContradiction;intro no
      have k : (p.trip r').1 ≤ t := by grind
      have rev : SameUntil r' r t := fun i => (same i).symm
      rw [(p.history rev k).1] at k;contradiction
    rw [p.before_end a,p.before_end c]
    exact (p.metric.ran_first all_sites p.unit (dated_opt p.data r) p.near p.small p.allowed).2
      _ _ _ (Drive.observance same)

theorem knows (p : StartCase J) : Knows (fun r => Drive.issue (p.segment r)) := by
  intro r r' _ _ h e;rw [Drive.cut_issue,Drive.cut_issue,p.prelude_same e]

end OnlineRTSP.Deterministic.StartCase

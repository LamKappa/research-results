import Word3.RankFrameLoop

/-! Every candidate gets a private tentative stamp after its backup. All
histogram calls are charged, and the backup is restored even on a
candidate which the subsequent test will reject. -/
namespace Word3.Rank.Deploy.Job
open Word3.Ram ScanRam
variable {E : Type} {p k a b c a' b' c' f s w K reserve j time r y : ℕ}
variable [hp : Fact p.Prime] {J : Job p k} {m source I : Store}
variable {P : Plan p J.dim a (b+c)} {Q : Plan p J.dim a' (b'+c')}
variable {engine step : Code} {S : Returns E p J.dim J.ell} {start probe : Evaluation}

def cProgram (p k K : ℕ) [Fact p.Prime] (engine step : Code) : Code :=
  .seq (prepare k) <| .seq step (accumulateC p k K engine)

def priceC (J : Job p k) (time : ℕ) :=
  J.prepareTime + J.total*139 + J.accumulatedPrice time + 179

def cEvaluation (J : Job p k) (K time : ℕ) (engine step : Code) : Evaluation :=
  ⟨cProgram p k K engine step,fun _ => J.priceC time⟩

theorem invokeC (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a' ≤ J.h) (prior : J.unchanged source m) (state : J.State b c P m)
    (mode : m (header k+12) = f) (h6 : m 6 = j) (safe : Word3.Ram.Fits w m)
    (emit : J.Emit source I r s w K engine time f j b' c' Q)
    (stamp_run : ∀ u, J.Trial source m f b c P u →
      ∃ v t, Run I r s w step u v t ∧ t ≤ J.total*139+177 ∧ J.Trial source m f b' c' Q v) :
    J.score I r s w (J.cEvaluation K time engine step) j (J.D.cert Q k) m := by
  obtain ⟨u,tu,ru,cu,trial⟩ := prepare_run I r valid cap prior state mode safe
  obtain ⟨v,tv,rv,cv,trial'⟩ := stamp_run u trial
  obtain ⟨out,t,ro,co,read,restore⟩ :=
    accumulateC_run valid cap ha trial' h6 emit (rv.safe (ru.safe safe))
  refine ⟨_,_,.seq ru (.seq rv ro),?_,read,restore⟩
  change tu + (tv+t+1) + 1 ≤ J.priceC time
  unfold priceC
  omega

def scoredParts (J : Job p k) (K time : ℕ) (engine : Code)
    (start probe : Evaluation) : Parts :=
  ⟨J.cEvaluation K time engine .skip,
   J.cEvaluation K time engine (stamp p k 0),
   J.cEvaluation K time engine (stamp p k 1),
   start,probe,J.cEvaluation K time engine (stamp p k 2)⟩

set_option maxHeartbeats 900000 in
theorem complete_calls (valid : J.Valid) (fit : J.Amount s w) (cap : J.Capacity s w K reserve)
    (emits : J.Weighted source I r s w K engine time S)
    (probes : J.Probes source I r s w S start probe y) :
    J.Calls source I r s w S (J.scoredParts K time engine start probe) y (J.priceC time) := by
  refine ⟨?_,?_,?_,probes.init,probes.loop,?_⟩
  · intro m prior state mode h6 safe
    exact invokeC (j := 0) (f := 0) (step := .skip) (a := 0) (b := 0) (c := 0)
      (a' := 0) (b' := 0) (c' := 0) (P := J.blankPlan) (Q := J.blankPlan)
      valid cap (Nat.zero_le _) prior state mode h6 safe emits.blank
      (fun u hu => ⟨u,1,.skip,by omega,hu⟩)
  · intro i hi
    refine ⟨?_,fun _ _ _ => le_rfl⟩
    intro j hj reached m prior state mode h6 safe
    exact invokeC (j := j) (f := 0) (b := 0) (c := 0) (b' := 0) (c' := 0) (step := stamp p k 0) valid cap hi prior state mode h6 safe
      (emits.high i hi j hj reached)
      (fun _ hu => trial_high I r valid fit hu (hu.index.trans h6) hj hi)
  · intro i hi
    refine ⟨?_,fun _ _ _ => le_rfl⟩
    intro j hj reached m prior state mode h6 safe
    exact invokeC (j := j) (f := 1) (b := i) (c := 0) (b' := i+1) (c' := 0) (step := stamp p k 1) valid cap le_rfl prior state mode h6 safe
      (emits.middle i hi j hj reached)
      (fun _ hu => trial_middle I r valid fit hu (hu.index.trans h6) hj hi)
  intro i hi
  refine ⟨?_,fun _ _ _ => le_rfl⟩
  intro j hj reached m prior state mode h6 safe
  exact invokeC (j := j) (f := 2) (b := J.l) (c := i) (b' := J.l) (c' := i+1) (step := stamp p k 2) valid cap le_rfl prior state mode h6 safe
    (emits.tail i hi j hj reached)
    (fun _ hu => trial_tail I r valid fit hu (hu.index.trans h6) hj hi)

end Word3.Rank.Deploy.Job

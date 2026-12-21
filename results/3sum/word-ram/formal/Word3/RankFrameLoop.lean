import Word3.RankFrameStep

namespace Word3.Rank.Deploy.Job
open Word3.Ram
variable {p k a b c f s w K reserve j time r i l : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m source origin I : Store}
variable {P : Plan p J.dim a (b+c)} {engine : Code}

def loopFrames (p k : ℕ) [Fact p.Prime] (engine : Code) : Code :=
  .loop (header k+39) (.seq (attemptFrame p k engine) (block (advanceFrame k)))

def frameStepPrice (J : Job p k) (time : ℕ) := J.framePrice time + (k+k)*85 + 148

theorem loopFrames_run (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (trial : J.Trial source origin f b c P m) (ptr : J.Pointers a K m)
    (count : i+l = J.coordinates) (tick : J.Tick i l (J.accrued P i) m) (h6 : origin 6 = j)
    (emit : J.Emit source I r s w K engine time f j b c P) (safe : Word3.Ram.Fits w m) :
    ∃ out t, Run I r s w (loopFrames p k engine) m out t ∧
      t ≤ l*J.frameStepPrice time+3 ∧ out (header k+40) = ↑(J.D.cert P k) ∧
      J.Trial source origin f b c P out := by
  have reg := cap.reg
  have ord := reg.order
  induction l generalizing i m with
  | zero =>
    have done : i = J.coordinates := count
    refine ⟨m,3,.stop (by omega) (by simpa using tick.leftRead),by simp,?_,trial⟩
    rw [tick.score,done,accrued_all valid]
  | succ l ih =>
    have hi : i < J.coordinates := by omega
    obtain ⟨u,tu,ru,cu,value,hu⟩ := attemptFrame_run valid cap ha trial ptr hi tick.frame h6 emit safe
    obtain ⟨v,rv,hv,ptr',tick'⟩ := advanceFrame_run I r valid cap ha hi (by omega : l ≤ J.coordinates)
      (hu.tick reg tick) (hu.ptr reg ptr) value
    have step := Run.seq ru rv
    obtain ⟨out,t,ro,co,answer,post⟩ :=
      ih (trial.move valid reg ((hu.shield reg).trans hv)) ptr' (by omega) tick' (step.safe safe)
    refine ⟨_,_,.next (by omega) (by rw [tick.leftRead];omega) step ro,?_,answer,post⟩
    rw [Nat.succ_mul]
    unfold frameStepPrice at *
    omega

def accumulateC (p k K : ℕ) [Fact p.Prime] (engine : Code) : Code :=
  .seq (initializeBatch p k K) (.seq (loopFrames p k engine) (restore k))

def accumulatedPrice (J : Job p k) (time : ℕ) :=
  J.startup + J.coordinates * J.frameStepPrice time + J.mirrorTime + 39

theorem accumulateC_run (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (trial : J.Trial source origin f b c P m) (h6 : origin 6 = j)
    (emit : J.Emit source I r s w K engine time f j b c P) (safe : Word3.Ram.Fits w m) :
    ∃ out t, Run I r s w (accumulateC p k K engine) m out t ∧
      t ≤ J.accumulatedPrice time ∧ out 0 = ↑(J.D.cert P k) ∧ J.intact origin out := by
  obtain ⟨u,ru,trial',ptr,tick⟩ := initialize_run I r valid cap ha trial
  have start : J.Tick 0 J.coordinates (J.accrued P 0) u := by rw [accrued_zero];exact tick
  obtain ⟨v,tv,rv,cv,read,hv⟩ := loopFrames_run valid cap ha trial' ptr
    (Nat.zero_add _) start h6 emit (ru.safe safe)
  obtain ⟨out,t,ro,co,answer,kept⟩ := restore_run I r cap (rv.safe (ru.safe safe)) hv.fixed hv.backup read
  exact ⟨_,_,.seq ru (.seq rv ro),by unfold accumulatedPrice;omega,answer,kept⟩

end Word3.Rank.Deploy.Job

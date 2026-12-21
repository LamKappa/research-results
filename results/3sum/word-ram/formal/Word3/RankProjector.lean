import Word3.RankMarkBoth

/-! Selector and collision-marker composition. All score subroutines
are executed on the same machine. The only supplied kernels still to
instantiate are the weighted C calls and the correction-count probe.
The instruction tree depends on fixed constants and these subprograms,
never on the job, number of rows, selected plan or cost functions. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram ScanRam
variable {E : Type} {p k s w y z budget : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m : Store} {parts : Parts} {S : Returns E p J.dim J.ell}

def projector (p k b κ : ℕ) [Fact p.Prime]
    (blank high middle start probe tail : Code) : Code :=
  .seq (.seq (boot p b κ k) (driver p k blank high middle start probe tail)) (markBoth k)

def Parts.program (parts : Parts) (p k b κ : ℕ) [Fact p.Prime] :=
  projector p k b κ parts.blank.code parts.high.code parts.middle.code
    parts.start.code parts.probe.code parts.tail.code

def totalPrice (J : Job p k) (parts : Parts) (y z : ℕ) :=
  J.selectTicks parts y z + J.markingPrice + 1

theorem projector_run (valid : J.Valid) (fit : J.Widths s w budget)
    (room : J.tmp+J.power ≤ s)
    (sv : S.Valid) (sb : 8^J.t * S.total ≤ budget)
    (input : J.Given m) (safe : Word3.Ram.Fits w m)
    (calls : J.Calls m (J.x.tape J.n) (inputWords J.n) s w S parts y z) :
    let Q := J.D.finish k J.h J.l S J.t
    ∃ out t, Run (J.x.tape J.n) (inputWords J.n) s w (parts.program p k J.b J.κ) m out t ∧
      t ≤ J.totalPrice parts y z ∧ J.Delivered Q.1 m out ∧ Word3.Ram.Fits w out ∧
      J.D.AC Q.1 J.n k ∧ Q.2.Valid ∧ Q.2.total*p^J.t ≤ 8^J.t*S.total := by
  obtain ⟨u,t,ru,cu,h⟩ := select_run valid fit sv sb input safe calls
  obtain ⟨out,t',rr,cv,done⟩ :=
    markBoth_run (J.x.tape J.n) (inputWords J.n) valid (fit.toFits.regions valid) room h.state
  have run := Run.seq ru rr
  exact ⟨_,_,run,Nat.add_le_add_right (Nat.add_le_add cu cv) _,
    ⟨h.prior.trans done.kept,done.labels,done.flags⟩,run.safe safe,
    Data.finish_bound valid.project valid.sizes valid.rank J.h J.l sv J.t⟩

end Word3.Rank.Deploy.Job

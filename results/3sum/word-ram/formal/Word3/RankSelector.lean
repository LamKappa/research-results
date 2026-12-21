import Word3.RankCompleteCalls
import Word3.RankProjectorState

/-! A single projection program with three embedded fixed subprograms.
Its only input-dependent control flow is the bounded RAM code. -/
namespace Word3.Rank.Deploy.Job
open Word3.Ram ScanRam
variable {E : Type} {p k s w K reserve time budget y : ℕ}
variable [hp : Fact p.Prime] {J : Job p k} {m : Store}
variable {engine : Code} {S : Returns E p J.dim J.ell} {start probe : Evaluation}

def selector (p k b κ K : ℕ) [Fact p.Prime] (engine init check : Code) :=
  projector p k b κ (cProgram p k K engine .skip)
    (cProgram p k K engine (stamp p k 0)) (cProgram p k K engine (stamp p k 1))
    init check (cProgram p k K engine (stamp p k 2))

def fullPrice (J : Job p k) (emission init check : ℕ) :=
  bootTime J +
    ((first p J.n).price 0 + J.priceB + J.priceC emission + 70 +
    cycleTime J.h (J.rowTime J.priceB (J.priceC emission)) +
    cycleTime J.l (J.rowTime J.priceB (J.priceC emission)) + init +
    cycleTime J.t (J.rowTime check (J.priceC emission)) + 72) + 1 + J.markingPrice + 1

theorem selector_run (valid : J.Valid) (fit : J.Widths s w budget)
    (room : J.tmp+J.power ≤ s) (cap : J.Capacity s w K reserve)
    (sv : S.Valid) (sb : 8^J.t * S.total ≤ budget)
    (input : J.Given m) (safe : Word3.Ram.Fits w m)
    (emits : J.Weighted m (J.x.tape J.n) (inputWords J.n) s w K engine time S)
    (probes : J.Probes m (J.x.tape J.n) (inputWords J.n) s w S start probe y) :
    let Q := J.D.finish k J.h J.l S J.t
    ∃ out t, Run (J.x.tape J.n) (inputWords J.n) s w
        (selector p k J.b J.κ K engine start.code probe.code) m out t ∧
      t ≤ J.fullPrice time (start.price 0) y ∧ J.State J.l J.t Q.1 out ∧
      J.Delivered Q.1 m out ∧ Word3.Ram.Fits w out ∧
      J.D.AC Q.1 J.n k ∧ Q.2.Valid ∧ Q.2.total*p^J.t ≤ 8^J.t*S.total :=
  projector_state valid fit room sv sb input safe
    (complete_calls valid fit.toAmount cap emits probes)

end Word3.Rank.Deploy.Job

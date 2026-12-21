import Word3.RankBatchStart

/-! Physical contract for one indicator-weighted matrix. The only
external subprograms in projection selection after the C reduction
are the charged emitter and the two charged return probes. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram ScanRam
variable {E : Type} {p k a : ℕ} [Fact p.Prime]

def Emit (J : Job p k) (source I : Store) (r s w K : ℕ) (code : Code)
    (time phase j b c : ℕ) (P : Plan p J.dim a (b+c)) : Prop :=
  ∀ (f g : ℤ → ℤ) (u : Store), J.unchanged source u → u 6 = j →
    J.Panel b c P phase J.weights (J.work a) f g u →
    Word3.Ram.Fits w u →
    J.emitFixed I r s w code time K (J.work a) P f g u

structure Weighted (J : Job p k) (source I : Store) (r s w K : ℕ) (code : Code)
    (time : ℕ) (S : Returns E p J.dim J.ell) : Prop where
  blank : J.Emit source I r s w K code time 0 0 0 0 J.blankPlan
  high : ∀ i < J.h, ∀ j < J.H, let P := J.D.leading k i; (J.D.highChecks P k).Reached (J.ordinal j) →
    J.Emit source I r s w K code time 0 j 0 0 (P.highStep (J.row j))
  middle : ∀ i < J.l, ∀ j < J.H, let P := J.D.middle k J.h i; (J.D.middleChecks P k).Reached (J.ordinal j) →
    J.Emit source I r s w K code time 1 j (i+1) 0 (P.lowStep (J.row j))
  tail : ∀ i < J.t, ∀ j < J.H, let Q := J.D.finish k J.h J.l S i; (J.D.tailChecks Q.1 Q.2 k).Reached (J.ordinal j) →
    J.Emit source I r s w K code time 2 j J.l (i+1) (Q.1.lowStep (J.row j))

structure Probes (J : Job p k) (source I : Store) (r s w : ℕ)
    (S : Returns E p J.dim J.ell) (start trial : Evaluation) (y : ℕ) : Prop where
  init : J.Warmup source I r s w (J.D.middle k J.h J.l) start S.total
  loop : ∀ i < J.t, let Q := J.D.finish k J.h J.l S i; J.ProbePass source I r s w J.l i Q.1 trial (J.D.tailChecks Q.1 Q.2 k) y

end Word3.Rank.Deploy.Job

import Word3.RankCycle

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition ScanRam
variable {E : Type} {p k a b c s w r y z budget : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {source m I : Store} {B C : Evaluation}

def highAt (J : Job p k) (source : Store) (i : ℕ) :=
  let P := J.D.leading k i
  J.Point source 0 0 0 P (J.D.bucket P k)

def middleAt (J : Job p k) (source : Store) (i : ℕ) :=
  let P := J.D.middle k J.h i
  J.Point source 1 i 0 P (J.D.bucket P k)

def tailAt (J : Job p k) (source : Store) (S : Returns E p J.dim J.ell) (i : ℕ) :=
  let Q := J.D.finish k J.h J.l S i
  J.Point source 2 J.l i Q.1 Q.2.total

def HighCalls (J : Job p k) (source I : Store) (r s w : ℕ) (C : Evaluation) (z : ℕ) :=
  ∀ i < J.h, let P := J.D.leading k i; J.Last source I r s w 0 0 P 0 C (J.D.highChecks P k) z

def MiddleCalls (J : Job p k) (source I : Store) (r s w : ℕ) (C : Evaluation) (z : ℕ) :=
  ∀ i < J.l, let P := J.D.middle k J.h i; J.Last source I r s w i 0 P 1 C (J.D.middleChecks P k) z

structure TailCalls (J : Job p k) (source I : Store) (r s w : ℕ)
    (S : Returns E p J.dim J.ell) (B C : Evaluation) (y z : ℕ) : Prop where
  probe : ∀ i < J.t, let Q := J.D.finish k J.h J.l S i; J.ProbePass source I r s w J.l i Q.1 B (J.D.tailChecks Q.1 Q.2 k) y
  last : ∀ i < J.t, let Q := J.D.finish k J.h J.l S i; J.Last source I r s w J.l i Q.1 2 C (J.D.tailChecks Q.1 Q.2 k) z

theorem high_cycle (valid : J.Valid) (fit : J.Widths s w budget)
    (last : J.HighCalls source I r s w C z) :
    J.Cycle I r s w 0 J.h (highRow p k C.code) (J.rowTime J.priceB z)
      (J.highAt source) := by
  have reg := fit.toFits.regions valid
  refine ⟨reg,by decide,?_,?_,?_,?_⟩
  · exact fun _ _ h => h.state.fixed.inputs.1.high
  · exact fun _ _ h => h.state.counts.high
  · exact fun _ _ _ h e => h.move valid reg e
  intro i hi m h hm
  obtain ⟨out,t,run,cost,he,hf,hs,hc⟩ :=
    high_row valid fit hi h.prior h.state h.phase h.cache hm (last i hi)
  exact ⟨_,_,run,cost,h.prior.trans he,hf,hs,hc⟩

theorem middle_cycle (valid : J.Valid) (fit : J.Widths s w budget)
    (last : J.MiddleCalls source I r s w C z) :
    J.Cycle I r s w 1 J.l (middleRow p k C.code) (J.rowTime J.priceB z)
      (J.middleAt source) := by
  have reg := fit.toFits.regions valid
  refine ⟨reg,by decide,?_,?_,?_,?_⟩
  · exact fun _ _ h => h.state.fixed.inputs.1.middle
  · exact fun _ _ h => h.state.counts.middle
  · exact fun _ _ _ h e => h.move valid reg e
  intro i hi m h hm
  obtain ⟨out,t,run,cost,he,hf,hs,hc⟩ :=
    middle_row valid fit hi h.prior h.state h.phase h.cache hm (last i hi)
  exact ⟨_,_,run,cost,h.prior.trans he,hf,hs,hc⟩

variable {S : Returns E p J.dim J.ell}

theorem tail_cycle (valid : J.Valid) (fit : J.Widths s w budget)
    (sv : S.Valid) (sb : 8^J.t * S.total ≤ budget)
    (last : J.TailCalls source I r s w S B C y z) :
    J.Cycle I r s w 2 J.t (tailRow p k B.code C.code) (J.rowTime y z)
      (J.tailAt source S) := by
  have reg := fit.toFits.regions valid
  refine ⟨reg,by decide,?_,?_,?_,?_⟩
  · exact fun _ _ h => h.state.fixed.inputs.1.tail
  · exact fun _ _ h => h.state.counts.tail
  · exact fun _ _ _ h e => h.move valid reg e
  intro i hi m h hm
  have bound := Data.finish_bound valid.project valid.sizes valid.rank J.h J.l sv i
  have width := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.out.pos : 0 < p^i)).trans
    (bound.2.2.trans ((Nat.mul_le_mul_right S.total (Nat.pow_le_pow_right
      (by decide : 0 < 8) hi.le)).trans sb))
  obtain ⟨out,t,run,cost,he,hf,hs,hc⟩ :=
    tail_row valid fit hi bound.2.1 width h.prior h.state h.phase h.cache hm
      (last.probe i hi) (last.last i hi)
  exact ⟨_,_,run,cost,h.prior.trans he,hf,hs,hc⟩

end Word3.Rank.Deploy.Job

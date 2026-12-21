import Word3.RankRowStep

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition ScanRam FieldRam DotRam
variable {E : Type} {p k a b c s w r y z budget : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m I source : Store} {B C : Evaluation}

structure ProbePass (J : Job p k) (source I : Store) (r s w : ℕ) (b c : ℕ)
    (P : Plan p J.dim a (b+c)) (B : Evaluation) (R : Checks J.Idx) (y : ℕ) :
    Prop where
  computed : J.Implements source I r s w b c P 2 B R.second R.first.Pass
  bound : ∀ j < J.H, R.first.Pass (J.ordinal j) → B.price j ≤ y

theorem tail_row {P : Plan p J.dim J.h (J.l+c)} {S : Returns E p J.dim J.ell}
    (valid : J.Valid) (fit : J.Widths s w budget) (hn : c < J.t)
    (sv : S.Valid) (sb : S.total ≤ budget)
    (prior : J.unchanged source m) (state : J.State J.l c P m) (phase : m (header k+12) = ↑(2:ℕ))
    (cache : J.CachedP P S.total m) (hm : Word3.Ram.Fits w m)
    (probe : J.ProbePass source I r s w J.l c P B (J.D.tailChecks P S k) y)
    (last : J.Last source I r s w J.l c P 2 C (J.D.tailChecks P S k) z) :
    let Q := J.D.tailNext P S k
    ∃ out t, Run I r s w (tailRow p k B.code C.code) m out t ∧ t ≤ J.rowTime y z ∧
      J.unchanged m out ∧ out (header k+12) = ↑(2:ℕ) ∧
      J.State J.l (c+1) Q.1 out ∧ J.CachedP Q.1 Q.2.total out := by
  have full := fit.toAmount
  have reg := fit.toFits.regions valid
  let R := J.D.tailChecks P S k
  let Q := fun i => P.lowStep (J.menuRow i)
  have price : J.Pay R B C y z := ⟨probe.bound,last.bound⟩
  obtain ⟨u,t,j,ru,cu,h⟩ := search_run (R := R) prior valid full state phase hm cache
    (Data.tail_sound P valid.project sv valid.rank)
    (tail_space (fit.limits valid) valid.sizes sb P _) Q (fun _ => P.lowStep_refines _)
    (fun _ => rfl) probe.computed last.computed price
  obtain ⟨v,t',rv,cv,state',keep⟩ := extend_tail I r valid full
    (h.memory.state valid reg state) h.position h.bound hn
  have frame := handover reg h.memory keep phase
  rw [h.row] at state'
  obtain ⟨h1,h2,h3⟩ := h.scores
  rw [h.chosen] at h1 h2 h3
  exact ⟨_,_,.seq ru rv,Nat.add_le_add_right (Nat.add_le_add cu cv) _,
    frame.1,frame.2,state',
    (keep.2.1 11 (by decide) (by decide)).trans h1,
    (keep.2.1 12 (by decide) (by decide)).trans h2,
    (keep.2.1 13 (by decide) (by decide)).trans h3⟩

def startTail (B : Code) := Raw.next (.const 6 0) (save B 12)

def Warmup (J : Job p k) (source I : Store) (r s w : ℕ)
    (P : Plan p J.dim J.h J.l) (B : Evaluation) (v : ℕ) : Prop :=
  ∀ m, J.unchanged source m → J.State J.l 0 P m → m (header k+12) = ↑(2:ℕ) → m 6 = 0 →
    Word3.Ram.Fits w m → J.score I r s w B 0 v m

theorem warmup_run {P : Plan p J.dim J.h J.l} (valid : J.Valid) (fit : J.Amount s w)
    (prior : J.unchanged source m) (state : J.State J.l 0 P m) (phase : m (header k+12) = ↑(2:ℕ))
    (cache : J.CachedB P m) (hm : Word3.Ram.Fits w m)
    (base : J.Warmup source I r s w P B y) :
    ∃ out t, Run I r s w (startTail B.code) m out t ∧ t ≤ B.price 0 + 34 ∧
      J.locked m out ∧ J.CachedP P y out := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  let u := set m 6 0
  have ru : Run I r s w (.atom (.const 6 0)) m u 16 :=
    atom_value (i := .const 6 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have fu : J.locked m u := fun i hi => set_ne _ _ (by unfold static at hi;omega)
  have hu := ru.safe hm
  have rB := base u (prior.trans (fu.control reg).1)
    (fu.state valid reg state) (((fu.control reg).2 _ (Or.inl rfl)).trans phase)
    (set_same _ _ _) hu
  obtain ⟨v,t,rv,cv,hb,fv,pv⟩ := rB.save_run reg hu 12 (by decide) (by decide)
  exact ⟨_,_,.seq ru rv,by omega,fu.trans fv,
    (pv 11 (by decide) (by decide) (by decide)).trans
      ((set_ne _ _ (by decide)).trans cache.1),hb,
    (pv 13 (by decide) (by decide) (by decide)).trans
      ((set_ne _ _ (by decide)).trans cache.2.2)⟩

end Word3.Rank.Deploy.Job

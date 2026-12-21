import Word3.RankCycles

namespace Word3.Rank.Deploy.Job
open Word3.Ram ScanRam DotRam
variable {E : Type} {p k a b c f g s w r y z budget : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {source m I : Store} {P : Plan p J.dim a (b+c)}

def switch (k g : ℕ) : Code := .atom (.const (header k+12) g)

theorem switch_run (I : Store) (r : ℕ) (valid : J.Valid) (reg : J.Regions s w)
    (h : J.Point source f b c P y m) (hg : g < 3) :
    ∃ out, Run I r s w (switch k g) m out 16 ∧ J.Point source g b c P y out := by
  have ord := reg.order
  let u := set m (header k+12) (g:ℤ)
  have run : Run I r s w (switch k g) m u 16 :=
    atom_value (i := .const (header k+12) g) (z := g)
      (by simp [Instr.access];omega) rfl (read_nat (by omega))
  have he (i) (hi : i ≠ header k+12) : u i = m i := set_ne _ _ hi
  have keep : J.preserve m u := fun _ hi =>
    he _ (by unfold retainedSlot inputSlot at hi;omega)
  have st := h.state
  refine ⟨_,run,h.prior.trans keep.inputs,set_same _ _ _,
    ⟨st.fixed.move valid reg keep,offsets_move reg valid st.offsets ?_,
      st.ids.move valid reg ?_,st.labels.move ?_,?_⟩,
    (he _ (by omega)).trans h.cache.1,(he _ (by omega)).trans h.cache.2.1,
    (he _ (by omega)).trans h.cache.2.2⟩
  · exact fun _ hi _ => he _ (by omega)
  · exact fun _ hi _ => he _ (by omega)
  · exact fun _ hi _ => he _ (by omega)
  obtain ⟨a,b,c,d,e,f⟩ := st.counts
  constructor <;> apply Eq.trans (he _ (by omega)) <;> assumption

structure Parts where
  blank : Evaluation
  high : Evaluation
  middle : Evaluation
  start : Evaluation
  probe : Evaluation
  tail : Evaluation

structure Calls (J : Job p k) (source I : Store) (r s w : ℕ)
    (S : Returns E p J.dim J.ell) (parts : Parts) (y z : ℕ) : Prop where
  blank : J.Baseline source I r s w parts.blank
  high : J.HighCalls source I r s w parts.high z
  middle : J.MiddleCalls source I r s w parts.middle z
  start : J.Warmup source I r s w (J.D.middle k J.h J.l) parts.start S.total
  tail : J.TailCalls source I r s w S parts.probe parts.tail y z

def driver (p k : ℕ) [Fact p.Prime] (blank high middle start probe tail : Code) :=
  Code.seq (seed p k blank) <|
  .seq (cycle k 0 (highRow p k high)) <|
  .seq (switch k 1) <|
  .seq (cycle k 1 (middleRow p k middle)) <|
  .seq (switch k 2) <|
  .seq (startTail start) (cycle k 2 (tailRow p k probe tail))

def Parts.code (parts : Parts) (p k : ℕ) [Fact p.Prime] :=
  driver p k parts.blank.code parts.high.code parts.middle.code
    parts.start.code parts.probe.code parts.tail.code

def driverTicks (J : Job p k) (parts : Parts) (y z : ℕ) :=
  J.seedTicks parts.blank + cycleTime J.h (J.rowTime J.priceB z) +
    cycleTime J.l (J.rowTime J.priceB z) + parts.start.price 0 +
    cycleTime J.t (J.rowTime y z) + 72

variable {S : Returns E p J.dim J.ell} {parts : Parts}

theorem driver_run (valid : J.Valid) (fit : J.Widths s w budget)
    (sv : S.Valid) (sb : 8^J.t * S.total ≤ budget)
    (prior : J.unchanged source m) (state : J.State 0 0 J.blankPlan m)
    (phase : m (header k+12) = 0) (safe : Word3.Ram.Fits w m)
    (calls : J.Calls source I r s w S parts y z) :
    ∃ out t, Run I r s w (parts.code p k) m out t ∧ t ≤ J.driverTicks parts y z ∧
      J.tailAt source S J.t out := by
  have reg := fit.toFits.regions valid
  obtain ⟨u,t,ru,ct,lock,cache⟩ :=
    seed_run valid fit.toAmount state phase prior safe calls.blank
  have start : J.highAt source 0 u :=
    ⟨prior.trans (lock.control reg).1,
      by simpa using ((lock.control reg).2 _ (Or.inl rfl)).trans phase,
      lock.state valid reg state,cache⟩
  obtain ⟨v,t₁,rv,c₁,point⟩ := (high_cycle valid fit calls.high).run start (ru.safe safe)
  obtain ⟨x,rx,hx⟩ := switch_run I r valid reg point (by decide : 1 < 3)
  have safeX := rx.safe (rv.safe (ru.safe safe))
  obtain ⟨d,t₂,rd,c₂,pointD⟩ := (middle_cycle valid fit calls.middle).run hx safeX
  obtain ⟨f,rf,hf⟩ := switch_run I r valid reg pointD (by decide : 2 < 3)
  have safeF := rf.safe (rd.safe safeX)
  obtain ⟨w₀,t₃,rw₀,c₃,lock',cache'⟩ :=
    warmup_run valid fit.toAmount hf.prior hf.state hf.phase hf.cache safeF calls.start
  have tail : J.tailAt source S 0 w₀ :=
    ⟨hf.prior.trans (lock'.control reg).1,
      ((lock'.control reg).2 _ (Or.inl rfl)).trans hf.phase,
      lock'.state valid reg hf.state,cache'⟩
  obtain ⟨out,t₄,ro,c₄,done⟩ :=
    (tail_cycle valid fit sv sb calls.tail).run tail (rw₀.safe safeF)
  exact ⟨_,_,.seq ru (.seq rv (.seq rx (.seq rd (.seq rf (.seq rw₀ ro))))),
    by unfold driverTicks;omega,done⟩

def select (p k b κ : ℕ) [Fact p.Prime] (parts : Parts) :=
  Code.seq (boot p b κ k) (parts.code p k)

def selectTicks (J : Job p k) (parts : Parts) (y z : ℕ) :=
  bootTime J + J.driverTicks parts y z + 1

theorem select_run (valid : J.Valid) (fit : J.Widths s w budget)
    (sv : S.Valid) (sb : 8^J.t * S.total ≤ budget)
    (input : J.Given m) (safe : Word3.Ram.Fits w m)
    (calls : J.Calls m (J.x.tape J.n) (inputWords J.n) s w S parts y z) :
    ∃ out t, Run (J.x.tape J.n) (inputWords J.n) s w (select p k J.b J.κ parts) m out t ∧
      t ≤ J.selectTicks parts y z ∧ J.tailAt m S J.t out := by
  obtain ⟨u,t,ru,ct,state,phase,prior,_,hu⟩ := boot_run valid fit.toFits input safe
  obtain ⟨out,t',rr,ct',done⟩ := driver_run valid fit sv sb prior state phase hu calls
  exact ⟨_,_,.seq ru rr,Nat.add_le_add_right (Nat.add_le_add ct ct') _,done⟩

end Word3.Rank.Deploy.Job

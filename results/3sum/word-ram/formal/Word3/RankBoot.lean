import Word3.RankProgress

/-! Boot the projection workspace from the original tape, compact primary
lists, one carry and the read-only shift matrix. No initial RAM word is
assumed zero and no output label, compact ID or score is an input. -/

namespace Word3.Rank.Deploy
open Word3.Ram Carry FieldRam Collision
variable {p k s w : ℕ} [hp : Fact p.Prime] {J : Job p k} {m : Store}

def initializeCounters (k : ℕ) : List Instr :=
  [.const (header k+8) 0,.const (header k+9) 0,.const (header k+10) 0,
   .const (header k+12) 0,.const (header k+24) 1,.const (header k+25) 1,.const (header k+26) 1]

def boot (p b κ k : ℕ) [Fact p.Prime] : Code :=
  .seq (cacheCode p b κ k) (.seq (initializeArrays k) (block (initializeCounters k)))

def bootTime (J : Job p k) := cacheTime J+1250*J.n+640

theorem counters_run (I : Store) (r : ℕ) (reg : J.Regions s w) (m : Store) :
    ∃ out, Run I r s w (block (initializeCounters k)) m out 120 ∧ J.Counters 0 0 0 out ∧
      out (header k+12) = 0 ∧ J.preserve m out ∧ ∀ i, reps k ≤ i → out i = m i := by
  let vals : List ℤ := [0,0,0,0,1,1,1]
  have ord := reg.order
  have ok : Ready I r s w m (initializeCounters k) vals := by
    simp [Ready,initializeCounters,vals,Instr.value,Instr.access]
    omega
  refine ⟨_,block_run ok,?_,?_,?_,?_⟩
  · constructor <;> simp [after,initializeCounters,vals,Instr.dest,Ram.set]
  · simp [after,initializeCounters,vals,Instr.dest,Ram.set]
  · intro i hi
    unfold Job.retainedSlot Job.inputSlot at hi
    exact after_fixed (by simp [initializeCounters,Fixed];omega) _ _
  intro i hi
  exact after_fixed (by simp [initializeCounters,Fixed];omega) _ _

theorem boot_run (valid : J.Valid) (fit : J.Fits s w) (input : J.Given m) (hm : Fits w m) :
    ∃ out t, Run (J.x.tape J.n) (inputWords J.n) s w (boot p J.b J.κ k) m out t ∧
      t ≤ bootTime J ∧ J.State 0 0 (Plan.empty p J.dim) out ∧
      out (header k+12) = 0 ∧ J.unchanged m out ∧
      (∀ i, J.tmp ≤ i → out i = m i) ∧ Fits w out := by
  have reg := fit.regions valid
  have ord := reg.order
  obtain ⟨u,t,ru,ht,cache,stable,high,_⟩ := cache_run valid fit input hm
  obtain ⟨v,b,rv,hb,cache',pos,hID,hlabels,pres,hv⟩ :=
    Job.blank_arrays (J.x.tape J.n) (inputWords J.n) cache valid reg
  obtain ⟨out,ro,counters,phase,fixed,ho⟩ :=
    counters_run (J.x.tape J.n) (inputWords J.n) reg v
  have run := Run.seq ru (Run.seq rv ro)
  have lenA : (unique J.x.A).length ≤ J.n := by
    rw [unique,List.length_map]
    exact (primaries_length _).trans valid.admissible.lengthA
  have lenB : (unique J.x.B).length ≤ J.n := by
    rw [unique,List.length_map]
    exact (primaries_length _).trans valid.admissible.lengthB
  have lenC : (unique J.x.C).length ≤ J.n := by
    rw [unique,List.length_map]
    exact (primaries_length _).trans valid.admissible.lengthC
  have zeroId (i) (hi : i < 3*J.n) : out (J.ids+i) = 0 :=
    (ho _ (by omega)).trans (hID _ hi)
  have cls : J.Classes (Plan.empty p J.dim) out := by
    constructor
    · exact KeyMap.initial (Collision.nodup _) (fun _ _ => rfl) (fun i hi => zeroId _ (by omega))
    · apply KeyMap.initial (Collision.nodup _) (fun _ _ => rfl)
      intro i hi
      rw [Nat.add_assoc]
      exact zeroId _ (by omega)
    · apply KeyMap.initial (Collision.nodup _) (fun _ _ => rfl)
      intro i hi
      rw [Nat.add_assoc]
      exact zeroId _ (by omega)
  have z (i) (hi : i < 4*J.total) : out (J.O+i) = 0 := (ho _ (by omega)).trans (hlabels i hi)
  have lab : J.Labels 0 0 (Plan.empty p J.dim) out := by
    constructor
    · intro i
      rw [z _ (by omega)]
      simp [Job.HCode,Packed.pack]
    · intro i
      rw [Nat.add_assoc,z _ (by omega)]
      simp [Job.DCode,Packed.pack]
    · intro i
      rw [Nat.add_assoc,z _ (by omega)]
      simp [Job.TCode,Packed.pack]
  have positions := Job.offsets_move reg valid pos (u := out) (fun i hi _ => ho i (by omega))
  exact ⟨_,_,run,by unfold bootTime;omega,⟨cache'.move valid reg fixed,positions,cls,lab,counters⟩,
    phase,(stable.trans pres.inputs).trans fixed.inputs,
    fun i hi => (ho _ (by omega)).trans ((hv _ hi).trans (high _ (by omega))),run.safe hm⟩

end Word3.Rank.Deploy

import Word3.RankSelectionLibrary

/-! The selector for a fixed kit and signed-weight exponent. The program
is chosen before n, the instance, the carry pattern and the local store.
The weighted correction and both return probes are executed in this run. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2300
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Word3.Setup.Selection
open Ram Probe.Axes Rank.Deploy Probe.Link
variable {κ p m k g W : ℕ} [hp : Fact p.Prime] {T : Routes.Kit κ p m k}

theorem linked (L : Launch.Library T W) {x : Prepare.Data T g}
    {q : Carry.Pattern (Scale.internal κ x.n)} {w : ℕ} {mem : Store}
    (geom : Launch.Size x q W) (h : Size x q L.K w) (width : (x.n+2)^L.M ≤ w)
    (given : (job x q).Given mem) (stored : Launch.Stored x q mem) (safe : Ram.Fits w mem) :
    ∃ out t, Run (x.inst.tape x.n) (inputWords x.n) (x.z^26606000) w (program L) mem out t ∧
      t ≤ price L x q ∧ Result x q w mem out := by
  let D := (job x q).machine (x.z^26606000) w
  have room : L.Room x q D := ⟨geom,h.fit.toFits,h.small,width,h.area.placed⟩
  have hv := job_valid x q
  obtain ⟨out,t,actual,bound,state,delivery,after,ac,v,limit⟩ :=
    Job.selector_run hv h.fit h.area.flags h.capacity (Launch.journal_valid x q)
      (Launch.journal_bound x q) given safe (room.weighted stored) (room.probes stored)
  exact ⟨out,t,actual,bound,h.fit.toFits,state,delivery,after,ac,v,limit⟩

theorem compile (T : Routes.Kit κ p m k) (g : ℕ) :
    ∃ code d e n₀, ∀ (x : Prepare.Data T g) (q : Carry.Pattern (Scale.internal κ x.n))
      (w : ℕ) (mem : Store), n₀ ≤ x.n → (x.n+2)^d ≤ w →
      (job x q).Given mem → Launch.Stored x q mem → Ram.Fits w mem →
      ∃ out t, Run (x.inst.tape x.n) (inputWords x.n) (x.z^26606000) w code mem out t ∧
        t ≤ charge x.n (x.z^29369650) e ∧ Result x q w mem out := by
  obtain ⟨W,hw⟩ := Launch.size_exists T g
  obtain ⟨L⟩ := Launch.library T W
  obtain ⟨d,n₀,hd⟩ := size T g L.K
  obtain ⟨e,he⟩ := cost L g
  refine ⟨program L,max d L.M,e,n₀,?_⟩
  intro x q w mem large width given stored safe
  have h := hd x q w large ((raised (size_two _) (le_max_left ..)).trans width)
  obtain ⟨out,t,run,bound,result⟩ := linked L (hw x q) h
    ((raised (size_two _) (le_max_right ..)).trans width) given stored safe
  exact ⟨out,t,run,bound.trans (he x q),result⟩

end Word3.Setup.Selection

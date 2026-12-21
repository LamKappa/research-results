import Word3.LinkTerminal

/-! A terminal invocation on the plan selected by the same carry. In the
universal call the data and work pointers may be placed arbitrarily.
The public specialization uses two times the rank arena or more. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1700
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W U κ k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

open Word3.Setup
variable {w : ℕ} {x : Prepare.Data T w} {q : Carry.Pattern (Scale.internal κ x.n)}
    {D : Device} {mem source : Store} {j i : ℕ}

namespace Terminal
variable (A : Terminal T w U) {loc base : ℕ} {f g : ℤ → ℤ}


abbrev planAt (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) (v : ℕ) :=
  let J := job x q
  (J.D.finish rankOrder J.h J.l (journal x q) v).1

theorem past {v : ℕ} (hv : v ≤ (job x q).t) (fit : (job x q).Fits D.words D.limit) (small : A.cutoff ≤ x.n)
    (word : (x.n+2)^A.eW ≤ D.limit)
    (space : base+reserve (job x q) A.K x.z ≤ D.words)
    (band : Band (job x q) A.W U loc base f g)
    (stored : Stored x q mem)
    (loaded : Loaded (job x q) (job x q).l v (planAt x q v) 2 loc base f g mem)
    (safe : Ram.Fits D.limit mem) :
    (job x q).emitFixed D.input D.length D.words D.limit A.body
      (Ram.charge x.n (x.z^29369650) A.e) A.K base (planAt x q v) f g mem := by
  let J := job x q
  have r : Dock A.engine x q D A.K base :=
    ⟨A.size x q,fit,le_rfl,small,A.engine_width word,space⟩
  have h := r.late (next:=false) band (v:=v) hv J.first_in hv
    (by trivial) loaded stored safe
  obtain ⟨y,t,run,cost,result,kept⟩ := h
  exact ⟨y,t,run,cost.trans (A.time x),result,kept⟩

abbrev plan (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) :=
  let J := job x q
  (J.D.finish rankOrder J.h J.l (journal x q) J.t).1

theorem call (fit : (job x q).Fits D.words D.limit) (small : A.cutoff ≤ x.n)
    (word : (x.n+2)^A.eW ≤ D.limit)
    (space : base+reserve (job x q) A.K x.z ≤ D.words)
    (band : Band (job x q) A.W U loc base f g)
    (stored : Stored x q mem)
    (loaded : Loaded (job x q) (job x q).l (job x q).t (plan x q) 2 loc base f g mem)
    (safe : Ram.Fits D.limit mem) :
    (job x q).emitFixed D.input D.length D.words D.limit A.body
      (Ram.charge x.n (x.z^29369650) A.e) A.K base (plan x q) f g mem :=
  A.past (v:=(job x q).t) le_rfl fit small word space band stored loaded safe

theorem run (small : A.cutoff ≤ x.n)
    (word : (x.n+2)^A.eW ≤ D.limit)
    (space : 2*offset x.z ≤ D.words) (width : D.words ≤ D.limit)
    (low : (job x q).tmp ≤ offset x.z)
    (left : ∀ a ∈ Grouped.keys x.inst.A, (f a).natAbs ≤ (x.n+2)^U)
    (right : ∀ b ∈ Grouped.keys x.inst.B, (g b).natAbs ≤ (x.n+2)^U)
    (stored : Stored x q mem)
    (state : (job x q).State (job x q).l (job x q).t (plan x q) mem)
    (mode : mem (Task.H+12)=2)
    (src : mem (Task.H+33)=offset x.z) (pos : mem (Task.H+34)=work x.n x.z)
    (a : ∀ i : Fin x.inst.a, mem (offset x.z+i.val)=f (x.inst.A i))
    (b : ∀ i : Fin x.inst.b, mem (offset x.z+x.inst.a+i.val)=g (x.inst.B i))
    (safe : Ram.Fits D.limit mem) :
    (job x q).emitFixed D.input D.length D.words D.limit A.body
      (Ram.charge x.n (x.z^29369650) A.e) A.K (work x.n x.z) (plan x q) f g mem :=
  A.call (A.fits low space width word) small word ((area small).trans space)
    ⟨left,right,low,positions x q,A.level x⟩ stored
    (Loaded.of_state state mode src pos a b) safe

end Terminal
end Word3.Probe.Link.Launch


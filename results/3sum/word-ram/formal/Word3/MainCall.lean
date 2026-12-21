import Word3.MainEmit
import Word3.MainWeightRows

/-! Run the terminal code inside one bounded local area. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1200
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
open Probe.Link.Launch
variable {j : Turn T w N K}
variable {a : Index T w N K}

theorem emitted (A : Terminal T w (U κ p w)) {a : Index T w N A.K} (r : Loaded a D s)
    (hw : ((data a).n+2)^A.eW ≤ D.limit) (hs : D.words ≤ D.limit) (hv : Ram.Fits D.limit s) :
    (J (data a) (carry a)).emitFixed D.input D.length (span (data a)) D.limit A.body
      (charge (data a).n ((data a).z^29369650) A.e) A.K
      (Terminal.work (data a).n (data a).z) (Terminal.plan (data a) (carry a))
      (f a) (g a) (view (parent a) s) := by
  have ready := (stage_active r.live).good
  obtain ⟨W,reg⟩ := ready.result.reg
  have fixed := ready.result.fixed
  refine A.run (D:=⟨D.input,D.length,span (data a),D.limit⟩) (x:=data a) (q:=carry a) (parent a).1.small hw
    (span_low (data a)) (page_bound (D:=D) (span_bound ready.enter) hs) (reg.boundary.trans (unit_offset _).le)
    (fun i _ => left_bound (data a) (carry a) (scheduled a) i) (fun i _ => right_bound (data a) (carry a) (scheduled a) i)
    fixed.shifts (terminal_state _ _ fixed) r.params.phase ?_ ?_ ?_ ?_
    (fun i => hv (Setup.ranks (data a)+i))
  · rw [←unit_offset (data a)];exact r.params.loc
  · rw [←target_eq (data a)];exact r.params.target
  · rw [←unit_offset (data a)];exact r.weights.local_left
  · rw [←unit_offset (data a)];exact r.weights.local_right

end Word3.Main

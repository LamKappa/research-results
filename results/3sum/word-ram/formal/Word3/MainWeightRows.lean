import Word3.MainInstalled
import Word3.MainPlan
import Word3.LastBridge

/-! Relate the two physical inputs to the emitter's local coordinates.
The same projection and the actual signed, zero-masked weights are used. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 780
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 90000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
open Probe.Link.Launch
variable {j : Turn T w N K}
variable {a : Index T w N K}

theorem first_addr (x : Prepare.Data T w) (i : ℕ) :
    Setup.ranks x + (unit x + i) = weight x + i := by
  rw [←Nat.add_assoc,pos]
theorem second_addr (x : Prepare.Data T w) (i : ℕ) :
    Setup.ranks x + (unit x + x.inst.a + i) = weight x + x.inst.a + i := by
  rw [←Nat.add_assoc,first_addr]

theorem Weights.local_left (h : Weights a s) (i : Fin (data a).inst.a) :
    view (parent a) s (unit (data a) + i.val) = f a ((data a).inst.A i) :=
  (congrArg s (first_addr (data a) i.val)).trans (h.left i)

theorem Weights.local_right (h : Weights a s) (i : Fin (data a).inst.b) :
    view (parent a) s (unit (data a) + (data a).inst.a + i.val) = g a ((data a).inst.B i) :=
  (congrArg s (second_addr (data a) i.val)).trans (h.right i)

theorem terminal_state (x : Prepare.Data T w) (q : Mask x) (r : Fixed x q s) :
    (J x q).State (J x q).l (J x q).t (Terminal.plan x q) s :=
  Eq.mp (congrArg (fun P => (J x q).State (J x q).l (J x q).t P s) (same_plan x q)) r.state

end Word3.Main

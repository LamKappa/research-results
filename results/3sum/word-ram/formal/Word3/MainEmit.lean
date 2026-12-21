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

def span (x : Prepare.Data T w) := 4*unit x
def sub (x : Prepare.Data T w) (D : Device) : Device :=
  ⟨D.input,D.length,span x,D.limit⟩

theorem span_bound (h : Enter j D s) : Setup.ranks j.x + span j.x ≤ D.words :=
  (before_end j.x 4 (by decide)).trans h.room

theorem unit_offset (x : Prepare.Data T w) : unit x = Terminal.offset x.z := by
  delta unit Terminal.offset
  exact congrArg (x.z ^ ·) (show arena = 26606000 by rfl)

theorem target_eq (x : Prepare.Data T w) : launch x = Terminal.work x.n x.z := by
  unfold launch Terminal.work
  exact congrArg (fun d => d + 2*x.n + 1) (unit_offset x)

theorem page_bound {x : Prepare.Data T w}
    (h : Setup.ranks x + span x ≤ D.words) (hs : D.words ≤ D.limit) :
    span x ≤ D.limit :=
  (Nat.le_add_left (span x) (Setup.ranks x)).trans (h.trans hs)

private theorem twice {a b : ℕ} (h : a = b) : 2*b ≤ 4*a := by omega

theorem span_low (x : Prepare.Data T w) : 2*Terminal.offset x.z ≤ span x :=
  twice (unit_offset x)

end Word3.Main

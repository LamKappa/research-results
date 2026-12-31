import BOne.MainSelector
import BOne.JobClock

/-! The selector program is obtained from one pair of charged emitter
branches covering every prefix for this design. Its instruction code,
word bound, time exponent and cutoff are fixed before all list data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 10240
namespace BOne.Main
open Word3 Word3.Ram Word3.Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

variable (x : Setup.Data T w) (c : Mask x) {W t : ℕ} {out y : Store} {C : Code}

theorem expanded (x : Setup.Data T w) :
    selected x = fun c => (x.turn c).final := rfl

theorem fixed_ready (e : (x.turn c).Effects y out W) : Fixed x c out := by
  constructor
  · rw [expanded x];exact e.state
  · rw [expanded x];exact e.delivered.flags

theorem level_turn : (x.turn c).z = x.z := by
  unfold Physical.Task.z Setup.Data.z Physical.Source.z
  exact congrArg (Size.level p m) (show (x.turn c).s = x.physical.s from rfl)

theorem turn_span : (x.turn c).z^Physical.Task.span = unit x :=
  congrArg (fun z => z^Physical.Task.span) (level_turn x c)

theorem turn_cost : (x.turn c).z^(Physical.Task.steps+2) = cost x :=
  congrArg (fun z => z^(Physical.Task.steps+2)) (level_turn x c)

theorem same_store
    (h : Run ((x.turn c).x.tape (x.turn c).n) (inputWords (x.turn c).n)
      ((x.turn c).z^Physical.Task.span) W C y out t) :
    Run (x.inst.tape x.n) (inputWords x.n) (unit x) W C y out t := by
  rw [turn_span] at h
  exact h

theorem same_clock (h : t ≤ charge (x.turn c).n ((x.turn c).z^(Physical.Task.steps+2)) 0) :
    t ≤ charge x.n (cost x) 0 := by
  rw [turn_cost] at h
  exact h

theorem same_region (h : (x.turn c).job.Regions ((x.turn c).z^Physical.Task.span) W) :
    (J x c).Regions (unit x) W := by
  rw [turn_span] at h
  exact h

end BOne.Main

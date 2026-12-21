import Word3.LinkStable

/-! The common weighted matrix interface. A variable number of
blocks, the selected merge level, every weight and the target's first
original position are determined by the resident state. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {U : ℕ}

namespace Sheet
variable {x : Sheet p m W U} {D : Device} {mem : Store} {next : Bool}

def level (next : Bool) (x : Sheet p m W U) :=
  (selected p m x.task.a (x.task.length next)).val

theorem below (b : Orbit.Fixed p (25*m)) (next : Bool) (x : Sheet p m W U) :
    level next x ≤ (panel b next x).len :=
  Nat.le_of_lt_succ (selected p m x.task.a (x.task.length next)).isLt

abbrev cells (x : Sheet p m W U) := x.task.matrix

theorem source (b : Orbit.Fixed p (25*m)) (W U : ℕ) (next : Bool) :
    Source (ctx b W U) (panel b next) :=
  (Task.source b W next).pull (down b W U)

theorem payments (b : Orbit.Fixed p (25*m)) (W U : ℕ) (next : Bool) :
    Payments (ctx b W U) (panel b next) cells fa fb cost := by
  refine ⟨fun _ _ h _ _ => h,?_,fun e => loadA e,fun e => loadB e,?_⟩
  · intro x a ha d hd
    rw [Int.natAbs_mul]
    exact times_bound (x.upperA a ha) (x.upperB d hd)
  · intro Y E π e j hj hi g hg f hf
    exact Task.location ((down b W U).chain e) j hj hi hg hf

theorem chosen_read (b : Orbit.Fixed p (25*m)) (W U : ℕ) (next : Bool) :
    NatFast (ctx b W U) (level next) :=
  (down b W U).nat
    (Word3.Panel.select_width (p:=p) (m:=m) (Task.width b W) (Task.depth b W next)).read

abbrev Engine (b : Orbit.Fixed p (25*m)) (W U : ℕ) (next : Bool) (hb : Axes.Ready b) :=
  Host.Writer (ctx b W U) (panel b next) (positive_batches hb.certified) cells
    fa fb cost (level next) (fun x => x.task.volume) (below b next)

theorem compile (b : Orbit.Fixed p (25*m)) (W U : ℕ) (next : Bool) (hb : Axes.Ready b) :
    Nonempty (Engine b W U next hb) :=
  Host.writer (payments b W U next) _ (source b W U next) (by change 0 ≤ 40;decide)
    (fun h => h) (chosen_read b W U next) (below b next)
    ((down b W U).nat (Task.capacity b W)) (fun x => Task.fits x.task)

end Sheet
end Word3.Probe.Link.Launch

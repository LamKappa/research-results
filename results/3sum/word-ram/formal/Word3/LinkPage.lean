import Word3.LinkApply
import Word3.RankPanel

/-! The correction pass sees a panel after its three projected labels
have been written. No equality-ID assumption is imposed. The same
code handles an existing tail and a trial label with one more row. -/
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

namespace Task

def installed (x : Task p m W) (b : Orbit.Fixed p (25*m)) :
    (next : Bool) → Rank.Plan p x.J.dim x.h (x.l+x.length next)
  | false => (x.Z b).1
  | true => (x.Z b).1.lowStep x.row

theorem current_high (x : Task p m W) (b : Orbit.Fixed p (25*m)) (next : Bool) :
    (x.installed b next).high = x.old.high := by
  cases next <;> exact x.high_eq

theorem current_band (x : Task p m W) (b : Orbit.Fixed p (25*m)) (next : Bool) :
    Rank.middleMap x.l (x.length next) (x.installed b next) = x.old.low := by
  cases next
  · exact x.band_eq
  · exact (Rank.middle_step (x.Z b).1 x.row).trans x.band_eq

theorem current_tail (x : Task p m W) (b : Orbit.Fixed p (25*m)) (next : Bool) :
    Rank.tailMap x.l (x.length next) (x.installed b next) = x.result b next := by
  cases next
  · exact x.tail_eq
  · exact (tail_cons (x.Z b).1 x.row).trans
      (congrArg (fun v => Rank.Plan.prepend v x.row) x.tail_eq)

end Task

structure Page (p m W U : ℕ) [Fact p.Prime] where
  sh : Sheet p m W U
  trial : Bool

namespace Page
variable {x : Page p m W U} {D : Device} {mem : Store}
  {Y : Type} {E : Context Y} {π : Y → Page p m W U} {a f : Y → ℕ}

abbrev task (x : Page p m W U) := x.sh.task
abbrev J (x : Page p m W U) := x.task.J
abbrev v (x : Page p m W U) := x.task.length x.trial
abbrev plan (b : Orbit.Fixed p (25*m)) (x : Page p m W U) := x.task.installed b x.trial
abbrev panel (b : Orbit.Fixed p (25*m)) (x : Page p m W U) := x.task.table b x.trial
abbrev site (x : Page p m W U) := x.task.matrix
abbrev fa (x : Page p m W U) := x.sh.fa
abbrev fb (x : Page p m W U) := x.sh.fb
abbrev debit (x : Page p m W U) := x.sh.cost
abbrev level (x : Page p m W U) := Sheet.level x.trial x.sh

structure Ready (b : Orbit.Fixed p (25*m)) (x : Page p m W U) (mem : Store) : Prop where
  fixed : x.J.Cache mem
  offsets : x.J.Offsets mem
  labels : x.J.Labels x.task.l x.v (plan b x) mem
  counts : x.J.Counters x.task.h x.task.l x.v mem
  shift : Schedule.Stored mem x.J.M (candidate b x.task.a)
  src : mem (Task.H+33) = x.sh.location
  base : mem (Task.H+34) = x.sh.base
  weights : Weights x.J x.sh.location x.fa x.fb mem

def HeldSlot (x : Page p m W U) (i : ℕ) :=
  x.J.static i ∨ x.J.tmp ≤ i ∧ i < x.sh.base

structure Input (b : Orbit.Fixed p (25*m)) (x : Page p m W U) (D : Device) : Prop where
  bound : x.sh.base ≤ D.length+9
  read : ∃ y, Ready b x y ∧ ∀ i, x.HeldSlot i → D.input (i-9)=y i

def ctx (b : Orbit.Fixed p (25*m)) (W U : ℕ) : Context (Page p m W U) where
  n x := x.J.n
  first := 0
  fence x := x.task.F
  ready x D _ := Input b x D
  stable h _ := h

theorem HeldSlot.bounds (x : Page p m W U) {i : ℕ} (h : x.HeldSlot i) :
    22 ≤ i ∧ i < x.sh.base := by
  have := x.task.areas
  have hlow : x.task.J.tmp ≤ x.sh.location := x.sh.lo
  have := x.sh.high
  change x.task.J.static i ∨ x.task.J.tmp ≤ i ∧ i < x.sh.base at h
  unfold Job.static at h
  omega

theorem fetch (e : Embeds E (ctx b W U) π)
    (addr : NatFast E a) (slot : ∀ y, (π y).HeldSlot (a y))
    (read : ∀ y z, Ready b (π y) z → z (a y)=(f y:ℤ))
    (bound : Bound E.n f) : NatFast E f := by
  apply NatFast.port (addr.sub (NatFast.const E 9)) _ bound
  intro y d m h
  have r : Input b (π y) d := e.ready h
  obtain ⟨u,hu,he⟩ := r.read
  have := r.bound
  have := HeldSlot.bounds _ (slot y)
  exact ⟨by omega,(he _ (slot y)).trans (read _ _ hu)⟩

end Page
end Word3.Probe.Link.Launch

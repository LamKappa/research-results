import Word3.LinkPadLevel

/-! One physical input family for all stages of the rank search.
Labels of shorter high and middle prefixes are extended inside the
reader. The original target count and order are unchanged. -/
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
variable {κ k : ℕ} {T : Routes.Kit κ p m k}

structure Stage (T : Routes.Kit κ p m k) (W U : ℕ) where
  sh : Sheet p m W U
  large : Scale.cutoff κ m k ≤ sh.task.J.n
  v : ℕ
  depth : v = DenseJob.depth m k sh.task.J.n
  copies : sh.task.a = k*v
  h : ℕ
  l : ℕ
  t : ℕ
  plan : Rank.Plan p sh.task.J.dim h (l+t)
  high : h ≤ highRows p m (k*v)
  middle : l ≤ lowRows p m (k*v)
  tail : t ≤ tailRows p m (k*v)
  stride : sh.task.J.h = highRows p m (k*v)

namespace Stage
variable (x : Stage T W U)

abbrev task := x.sh.task
abbrev J := x.sh.task.J
abbrev a := k*x.v
abbrev data := Pad.labels x.J.D x.plan x.high x.middle

def dense : DenseJob.Task T U where
  n := x.J.n
  large := x.large
  v := x.v
  rounds := x.depth
  e := x.t
  tail := x.tail
  data := x.data
  a := item x.J.x.A
  b := item x.J.x.B
  c := item x.J.x.C
  orderA := item_index _
  orderB := item_index _
  orderC := item_index _
  lengthA := (Grouped.card_keys _).trans x.task.valid.admissible.lengthA
  lengthB := (Grouped.card_keys _).trans x.task.valid.admissible.lengthB
  rows := x.J.x.c
  lengthC := x.task.valid.admissible.lengthC
  position := primaryIndex x.J.x.C
  boundC := fun _ h => Task.primary_lt h
  inject := fun _ h _ e => Task.primary_inj h e
  fa := x.sh.fa
  fb := x.sh.fb
  leftSize := x.sh.upperA
  rightSize := x.sh.upperB

structure Ready (y : Store) : Prop where
  fixed : x.J.Cache y
  offsets : x.J.Offsets y
  labels : x.J.Labels x.l x.t x.plan y
  counts : x.J.Counters x.h x.l x.t y
  shift : Schedule.Stored y x.J.M (candidate T.block x.a)
  src : y (Task.H+33) = x.sh.location
  base : y (Task.H+34) = x.sh.base
  weights : Weights x.J x.sh.location x.sh.fa x.sh.fb y

def HeldSlot (i : ℕ) := x.J.static i ∨ x.J.tmp ≤ i ∧ i < x.sh.base
structure Input (D : Device) : Prop where
  bound : x.sh.base ≤ D.length+9
  read : ∃ y, x.Ready y ∧ ∀ i, x.HeldSlot i → D.input (i-9)=y i

def ctx (T : Routes.Kit κ p m k) (W U : ℕ) : Context (Stage T W U) where
  n x := x.J.n
  first := 0
  fence x := x.task.F
  ready x D _ := x.Input D
  stable h _ := h

theorem matrix_shape : x.task.J.size = x.a * bitsPer p m x.a := by
  have eq : x.task.J.size = x.task.a * bitsPer p m x.task.a := x.task.size
  rw [x.copies] at eq
  exact eq

theorem HeldSlot.bounds (x : Stage T W U) {i : ℕ} (h : x.HeldSlot i) :
    22 ≤ i ∧ i < x.sh.base := by
  have := x.task.areas
  have hlow : x.task.J.tmp ≤ x.sh.location := x.sh.lo
  have := x.sh.high
  change x.task.J.static i ∨ x.task.J.tmp ≤ i ∧ i < x.sh.base at h
  unfold Job.static at h
  omega

end Stage
end Word3.Probe.Link.Launch

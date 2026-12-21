import Word3.LinkPageSource

/-! Connecting the current-plan source to actual signed weights,
the first representative target row and the uniform writer. -/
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
namespace Page
variable {x : Page p m W U} {D : Device} {mem : Store}
  {Y : Type} {E : Context Y} {π : Y → Page p m W U} {a f : Y → ℕ}

theorem weightBase (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.sh.location) :=
  fetch (ctx b W U).self (NatFast.const _ (Task.H+33))
    (fun x => .inl (by have := x.task.areas;simp only [J,Task.H,Job.static,id_eq];omega))
    (fun _ _ h => h.src) ⟨W,fun x => x.sh.bound⟩

theorem fetchInt (e : Embeds E (ctx b W U) π)
    (addr : NatFast E a) (slot : ∀ y, (π y).HeldSlot (a y))
    {f : Y → ℤ} (read : ∀ y z, Ready b (π y) z → z (a y)=f y)
    (bound : ∀ y, (f y).natAbs ≤ ((π y).task.J.n+2)^U) : Fast E f := by
  apply Fast.port (addr.sub (NatFast.const E 9)) _ ⟨U,fun y => by rw [e.n];exact bound y⟩
  intro y d m h
  have r : Input b (π y) d := e.ready h
  obtain ⟨u,hu,he⟩ := r.read
  have := r.bound
  have := HeldSlot.bounds _ (slot y)
  exact ⟨by omega,(he _ (slot y)).trans (read _ _ hu)⟩

theorem weightA (e : Embeds E (ctx b W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).task.J.x.A).card) :
    Fast E (fun y => (π y).fa (item (π y).task.J.x.A (j y))) := by
  have pos : NatFast E (fun y => primaryIndex (π y).J.x.A (item (π y).J.x.A (j y))) :=
    ((leftSide b W U).pos e j hj hi).change fun _ => Nat.zero_add _
  apply fetchInt e ((e.nat (weightBase b W U)).add pos)
  · intro y
    have := Task.primary_lt ((item_index _).member (hi y))
    have h1 := (π y).sh.lo
    have h2 := (π y).sh.high
    right
    unfold J task at *
    omega
  · exact fun y _ h => h.weights.1 _ ((item_index _).member (hi y))
  · exact fun y => (π y).sh.upperA _ ((item_index _).member (hi y))

theorem weightB (e : Embeds E (ctx b W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).task.J.x.B).card) :
    Fast E (fun y => (π y).fb (item (π y).task.J.x.B (j y))) := by
  have pos : NatFast E (fun y => (π y).J.x.a+
      primaryIndex (π y).J.x.B (item (π y).J.x.B (j y))) :=
    (rightSide b W U).pos e j hj hi
  apply fetchInt e ((e.nat (weightBase b W U)).add pos)
  · intro y
    have := Task.primary_lt ((item_index _).member (hi y))
    have h1 := (π y).sh.lo
    have h2 := (π y).sh.high
    right
    unfold J task at *
    omega
  · exact fun y _ h => h.weights.2 _ ((item_index _).member (hi y))
  · exact fun y => (π y).sh.upperB _ ((item_index _).member (hi y))

theorem target (e : Embeds E (ctx b W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).task.J.x.C).card) :
    NatFast E (fun y => primaryIndex (π y).task.J.x.C (item (π y).task.J.x.C (j y))) := by
  have c := (targetSide b W U).pos e j hj hi
  have n := e.nat ((lengthA b W U).add (lengthB b W U))
  exact (c.sub n).change fun _ => Nat.add_sub_cancel_left _ _

theorem payments (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Payments (ctx b W U) (panel b) site fa fb debit := by
  refine ⟨fun _ _ h _ _ => h,?_,fun e => weightA e,fun e => weightB e,?_⟩
  · intro x a ha d hd
    rw [Int.natAbs_mul]
    exact times_bound (x.sh.upperA a ha) (x.sh.upperB d hd)
  · intro Y E π e j hj hi g hg f hf
    have H := (high_width b W U).pull e
    have R := (restore_high (m:=m) ((width b W U).pull e) hg hf).label H
    exact ((target e j hj hi).mul (H.capacity p)).add R

theorem below (b : Orbit.Fixed p (25*m)) (x : Page p m W U) :
    x.level ≤ (panel b x).len := Sheet.below b x.trial x.sh

abbrev Engine (b : Orbit.Fixed p (25*m)) (W U : ℕ) (hb : Axes.Ready b) :=
  Host.Writer (ctx b W U) (panel b) (positive_batches hb.certified) site fa fb debit
    level (fun x => x.task.volume) (below b)

theorem compile (b : Orbit.Fixed p (25*m)) (W U : ℕ) (hb : Axes.Ready b) :
    Nonempty (Engine b W U hb) :=
  Host.writer (payments b W U) _ (source b W U) (by change 0 ≤ 40;decide)
    (fun h => h) (Word3.Panel.select_width (p:=p) (m:=m) (width b W U) (tail b W U)).read
    (below b) ((lengthC b W U).mul ((high_width b W U).capacity p)) (fun x => Task.fits x.task)

end Page
end Word3.Probe.Link.Launch

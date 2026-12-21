import Word3.LinkStageSource

/-! One Interface over all H, D and tail phases, including both empty
prefixes. The code supplied by DenseJob can be compiled once on it. -/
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

namespace Stage
variable {x : Stage T W U} {D : Device} {mem : Store} {Y : Type}
  {E : Context Y} {π : Y → Stage T W U} {a f : Y → ℕ}

theorem weightBase (T : Routes.Kit κ p m k) (W U : ℕ) :
    NatFast (ctx T W U) (fun x => x.sh.location) :=
  fetch (ctx T W U).self (NatFast.const _ (Task.H+33))
    (fun x => .inl (by have := x.areas;simp only [Task.H,Job.static,id_eq];omega))
    (fun _ _ h => h.src) ⟨W,fun x => x.sh.bound⟩

theorem fetchInt (e : Embeds E (ctx T W U) π)
    (addr : NatFast E a) (slot : ∀ y, (π y).HeldSlot (a y))
    {f : Y → ℤ} (read : ∀ y z, (π y).Ready z → z (a y)=f y)
    (bound : ∀ y, (f y).natAbs ≤ ((π y).J.n+2)^U) : Fast E f := by
  apply Fast.port (addr.sub (NatFast.const E 9)) _ ⟨U,fun y => by rw [e.n];exact bound y⟩
  intro y d m h
  have r : (π y).Input d := e.ready h
  obtain ⟨u,hu,he⟩ := r.read
  have := r.bound
  have := HeldSlot.bounds _ (slot y)
  exact ⟨by omega,(he _ (slot y)).trans (read _ _ hu)⟩

theorem weightA (e : Embeds E (ctx T W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).J.x.A).card) :
    Fast E (fun y => (π y).sh.fa (item (π y).J.x.A (j y))) := by
  have pos : NatFast E (fun y => primaryIndex (π y).J.x.A (item (π y).J.x.A (j y))) :=
    ((leftSide T W U).pos e j hj hi).change fun _ => Nat.zero_add _
  apply fetchInt e ((e.nat (weightBase T W U)).add pos)
  · intro y
    have := Task.primary_lt ((item_index _).member (hi y))
    have h1 := (π y).sh.lo
    have h2 := (π y).sh.high
    right
    unfold J at *
    omega
  · exact fun y _ h => h.weights.1 _ ((item_index _).member (hi y))
  · exact fun y => (π y).sh.upperA _ ((item_index _).member (hi y))

theorem weightB (e : Embeds E (ctx T W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).J.x.B).card) :
    Fast E (fun y => (π y).sh.fb (item (π y).J.x.B (j y))) := by
  have pos : NatFast E (fun y => (π y).J.x.a+
      primaryIndex (π y).J.x.B (item (π y).J.x.B (j y))) :=
    (rightSide T W U).pos e j hj hi
  apply fetchInt e ((e.nat (weightBase T W U)).add pos)
  · intro y
    have := Task.primary_lt ((item_index _).member (hi y))
    have h1 := (π y).sh.lo
    have h2 := (π y).sh.high
    right
    unfold J at *
    omega
  · exact fun y _ h => h.weights.2 _ ((item_index _).member (hi y))
  · exact fun y => (π y).sh.upperB _ ((item_index _).member (hi y))

theorem target (e : Embeds E (ctx T W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).J.x.C).card) :
    NatFast E (fun y => primaryIndex (π y).J.x.C (item (π y).J.x.C (j y))) := by
  have c := (targetSide T W U).pos e j hj hi
  have n := e.nat ((lengthA T W U).add (lengthB T W U))
  exact (c.sub n).change fun _ => Nat.add_sub_cancel_left _ _

theorem payments (T : Routes.Kit κ p m k) (W U : ℕ) :
    Payments (ctx T W U) (fun x => x.dense.panel) (fun x => x.dense.array)
      (fun x => x.sh.fa) (fun x => x.sh.fb) (fun x => x.dense.deltaBound) := by
  refine ⟨fun _ _ h _ _ => h,fun x => x.dense.margin,fun e => weightA e,fun e => weightB e,?_⟩
  intro Y E π e j hj hi g hg f hf
  have H := (high_width T W U).pull e
  have R := (restore_high (m:=m) ((width T W U).pull e) hg hf).label H
  exact ((target e j hj hi).mul (H.capacity p)).add R

theorem interface (T : Routes.Kit κ p m k) (W U : ℕ) :
    DenseJob.Interface (ctx T W U) (fun x => x.dense) :=
  ⟨fun _ => rfl,depth_read T W U,
    (lengthC T W U).mul ((high_width T W U).capacity p),
    source T W U,payments T W U⟩

end Stage
end Word3.Probe.Link.Launch

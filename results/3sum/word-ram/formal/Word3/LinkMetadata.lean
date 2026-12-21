import Word3.LinkTape

/-! Access to the actual projection workspace. Every use of a descriptor
is compiled as a protected input read through the caller wrapper. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}
variable {Y : Type} {E : Context Y} {π : Y → Task p m W} {a f : Y → ℕ}

theorem fetch (e : Embeds E (ctx b W) π)
    (addr : NatFast E a) (static : ∀ y, (π y).J.static (a y))
    (read : ∀ y z, Permanent b (π y) z → z (a y)=(f y:ℤ))
    (bound : Bound E.n f) : NatFast E f :=
  NatFast.port (addr.sub (NatFast.const E 9)) (fun {y _ _} ready =>
    Input.actual (e.ready ready) (static y) (read y)) bound

theorem fixed (e : Embeds E (ctx b W) π) (i : ℕ)
    (static : ∀ y, (π y).J.static i)
    (read : ∀ y z, Permanent b (π y) z → z i=(f y:ℤ))
    (bound : ∀ y, f y ≤ (π y).J.tmp) : NatFast E f :=
  fetch e (NatFast.const E i) static read
    ⟨W,fun y => by rw [e.n];exact (bound y).trans (π y).memory⟩

abbrev H := Rank.Deploy.header rankOrder

theorem width (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    Width (ctx b W) (fun x => x.a) := by
  have hz : LogCount (ctx b W).n (fun x => x.a) := ⟨W,fun x => x.blocks⟩
  refine ⟨fetch (ctx b W).self (NatFast.const _ (H+19))
    ?_ (fun _ _ h => h.1.fixed.blocks) hz.tiny.bound,hz⟩
  intro x
  have := x.areas
  simp only [Job.static,H,id_eq]
  omega

theorem tail_read (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    Width (ctx b W) (fun x => x.v) := by
  have a := width b W
  have len := a.left (Scale.tailRows p m)
  refine ⟨?_,len.short.of_le (fun x => x.tail)⟩
  exact fetch (ctx b W).self (NatFast.const _ (H+10))
    (fun x => by have := x.areas;simp only [H,Job.static,id_eq];omega)
    (fun _ _ h => h.1.counts.tail)
    (len.read.word.of_le (fun x => x.tail))

theorem depth (b : Orbit.Fixed p (25*m)) (W : ℕ) (next : Bool) :
    Width (ctx b W) (fun x => x.length next) := by
  cases next
  · exact tail_read b W
  · exact (tail_read b W).add (Width.const _ 1)

theorem high_width (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    Width (ctx b W) (fun x => x.h) := (width b W).left (Scale.prefixRows p m)
theorem middle_width (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    Width (ctx b W) (fun x => x.l) := (width b W).left (Scale.bandRows p m)

theorem trial_index (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.j) := by
  apply NatFast.port (NatFast.const _ 5)
  · intro x D m h
    have hin : Input b x D := h
    have := hin.high
    have := x.areas
    exact ⟨by omega,hin.index⟩
  · exact ⟨W,fun x => x.menu.le.trans (x.height.trans x.memory)⟩

end Task
end Word3.Probe.Link.Launch

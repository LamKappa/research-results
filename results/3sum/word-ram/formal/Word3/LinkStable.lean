import Word3.LinkSheet

/-! Preservation of all source reads, including the fixed matrix and
the protected weight area. -/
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

theorem stable {s : ℕ} (h : Host.point x.base s D (ctx b W U) x mem)
    {u : Store} (e : Host.quiet x.base s mem u) :
    Host.point x.base s D (ctx b W U) x u := by
  have h0 := x.task.areas
  have h1 := x.lo
  have h2 := x.high
  have q : Input b x (Host.localDev D x.base s mem) := h
  have he (i : ℕ) (hi : 22 ≤ i) (ht : i<x.base) :
      (Host.localDev D x.base s u).input (i-9) = (Host.localDev D x.base s mem).input (i-9) := by
    change u (9+(i-9))=mem (9+(i-9))
    rw [Nat.add_sub_of_le (by omega)]
    exact e _ (by omega) (.inr hi) (.inl ht)
  refine ⟨Task.stable (D:=D) (x:=x.task) (b:=b) (by omega) q.fields e,q.room,
    (he _ (by unfold Task.H;omega) (by unfold Task.H;omega)).trans q.location,?_,?_⟩
  · intro a ha
    have := Task.primary_lt ha
    exact (he _ (by omega) (by omega)).trans (q.first a ha)
  · intro b hb
    have := Task.primary_lt hb
    exact (he _ (by omega) (by omega)).trans (q.second b hb)

variable {Y : Type} {E : Context Y} {π : Y → Sheet p m W U}

theorem loadA (e : Embeds E (ctx b W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).task.J.x.A).card) :
    Fast E (fun y => (π y).fa (item (π y).task.J.x.A (j y))) := by
  have pos := Task.position_fast (Task.A b) ((down b W U).chain e) j hj hi
  have p0 : NatFast E (fun y => primaryIndex (π y).task.J.x.A (item (π y).task.J.x.A (j y))) :=
    pos.change fun _ => Nat.zero_add _
  have addr := ((e.nat (base_read b W U)).add p0).sub (NatFast.const E 9)
  apply Fast.port addr
  · intro y D m h
    have q : Input b (π y) D := e.ready h
    have ha := (item_index (π y).task.J.x.A).member (hi y)
    have := Task.primary_lt ha
    have := (π y).high
    have := (π y).lo
    have := (π y).task.areas
    have := q.room
    exact ⟨by omega,q.first _ ha⟩
  · exact ⟨U,fun y => by rw [e.n]; exact (π y).upperA _ ((item_index _).member (hi y))⟩

theorem loadB (e : Embeds E (ctx b W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).task.J.x.B).card) :
    Fast E (fun y => (π y).fb (item (π y).task.J.x.B (j y))) := by
  have pos := Task.position_fast (Task.B b) ((down b W U).chain e) j hj hi
  have p0 : NatFast E (fun y => (π y).task.J.x.a +
      primaryIndex (π y).task.J.x.B (item (π y).task.J.x.B (j y))) := pos
  have addr := ((e.nat (base_read b W U)).add p0).sub (NatFast.const E 9)
  apply Fast.port addr
  · intro y D m h
    have q : Input b (π y) D := e.ready h
    have ha := (item_index (π y).task.J.x.B).member (hi y)
    have := Task.primary_lt ha
    have := (π y).high
    have := (π y).lo
    have := (π y).task.areas
    have := q.room
    exact ⟨by omega,q.second _ ha⟩
  · exact ⟨U,fun y => by rw [e.n];exact (π y).upperB _ ((item_index _).member (hi y))⟩

end Sheet
end Word3.Probe.Link.Launch

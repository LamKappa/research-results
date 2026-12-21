import Word3.LinkSite
import Word3.MergeIndex

/-! Weight input is indexed by original positions, concatenating
side A and side B. Only first occurrences are consulted. Cells
suppressed by a later mask may be retained with weight zero. -/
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

def Weights (J : Job p rankOrder) (location : ℕ) (fa fb : ℤ → ℤ) (y : Store) :=
  (∀ a ∈ Grouped.keys J.x.A, y (location+primaryIndex J.x.A a)=fa a) ∧
  (∀ b ∈ Grouped.keys J.x.B, y (location+(J.x.a+primaryIndex J.x.B b))=fb b)

structure Sheet (p m W U : ℕ) [Fact p.Prime] where
  task : Task p m W
  location : ℕ
  base : ℕ
  fa : ℤ → ℤ
  fb : ℤ → ℤ
  upperA : ∀ a ∈ Grouped.keys task.J.x.A, (fa a).natAbs ≤ (task.J.n+2)^U
  upperB : ∀ b ∈ Grouped.keys task.J.x.B, (fb b).natAbs ≤ (task.J.n+2)^U
  lo : task.J.tmp ≤ location
  high : location + (task.J.x.a+task.J.x.b) ≤ base
  bound : location ≤ (task.J.n+2)^W

namespace Sheet
variable {x : Sheet p m W U} {D : Device} {mem : Store}

abbrev cost (x : Sheet p m W U) := (x.task.J.n+2)^(U+U)
abbrev panel (b : Orbit.Fixed p (25*m)) (next : Bool) (x : Sheet p m W U) := x.task.table b next

def tag (b : Orbit.Fixed p (25*m)) (x : Sheet p m W U) (y : Store) :=
  Task.Permanent b x.task y ∧ y (Task.H+33)=x.location ∧ y (Task.H+34)=x.base ∧
    Weights x.task.J x.location x.fa x.fb y

structure Input (b : Orbit.Fixed p (25*m)) (x : Sheet p m W U) (D : Device) : Prop where
  fields : Task.Input b x.task D
  room : x.base ≤ D.length+9
  location : D.input (Task.H+33-9)=x.location
  first : ∀ a ∈ Grouped.keys x.task.J.x.A,
    D.input (x.location+primaryIndex x.task.J.x.A a-9)=x.fa a
  second : ∀ b ∈ Grouped.keys x.task.J.x.B,
    D.input (x.location+(x.task.J.x.a+primaryIndex x.task.J.x.B b)-9)=x.fb b

def ctx (b : Orbit.Fixed p (25*m)) (W U : ℕ) : Context (Sheet p m W U) where
  n x := x.task.J.n
  first := 0
  fence x := x.task.F
  ready x D _ := Input b x D
  stable h _ := h

theorem down (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Embeds (ctx b W U) (Task.ctx b W) task :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.fields⟩

theorem base_read (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.location) := by
  apply NatFast.port (NatFast.const _ (Task.H+33-9))
  · intro x D m h
    have q : Input b x D := h
    have := x.task.areas
    have := x.lo
    have := x.high
    have := q.room
    exact ⟨by unfold Task.H;omega,q.location⟩
  · exact ⟨W,fun x => x.bound⟩

theorem origin {s : ℕ} (h : tag b x mem) (cur : mem 14=x.task.j) :
    Host.point x.base s D (ctx b W U) x mem := by
  have h0 := x.task.areas
  have h1 := x.lo
  have h2 := x.high
  refine ⟨Task.visible (h1.trans (by omega)) h.1 cur,?_,?_,?_,?_⟩
  · change x.base ≤ x.base-9+9;omega
  · change mem (9+(Task.H+33-9))=x.location
    rw [Nat.add_sub_of_le (by unfold Task.H;omega)]
    exact h.2.1
  · intro a ha
    change mem (9+(x.location+primaryIndex x.task.J.x.A a-9))=_
    rw [Nat.add_sub_of_le (by omega)]
    exact h.2.2.2.1 _ ha
  · intro b hb
    change mem (9+(x.location+(x.task.J.x.a+primaryIndex x.task.J.x.B b)-9))=_
    rw [Nat.add_sub_of_le (by omega)]
    exact h.2.2.2.2 _ hb

end Sheet
end Word3.Probe.Link.Launch

import Word3.LinkPanel

/-! Abstraction of the three original columns and one installed shift
matrix. A pass ordinal is decoded by the program, not stored in a list
of all passes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}
variable {P : X → Panel α b} {Y : Type} {E : Context Y} {π : Y → X}

structure Source (C : Context X) (P : X → Panel α b) : Prop where
  d : Width C (fun x => (P x).d)
  a : Width C (fun x => (P x).a)
  v : Width C (fun x => (P x).v)
  shift : Schedule.Access C (M:=fun x => (P x).a) (N:=fun x => (P x).len)
    (fun x => (P x).R)
  left : Reads C (k:=k) (a:=fun x => (P x).a) (d:=fun x => (P x).d) (v:=fun x => (P x).v)
    (fun x => (P x).L.left.card) (fun x => (P x).L.x ∘ (P x).ξ)
  right : Reads C (k:=k) (a:=fun x => (P x).a) (d:=fun x => (P x).d) (v:=fun x => (P x).v)
    (fun x => (P x).L.right.card) (fun x => (P x).L.y ∘ (P x).η)
  target : Reads C (k:=k) (a:=fun x => (P x).a) (d:=fun x => (P x).d) (v:=fun x => (P x).v)
    (fun x => (P x).L.target.card) (fun x => (P x).L.z ∘ (P x).ζ)

namespace Source
omit [Fact p.Prime]

theorem pull (h : Source C P) (e : Embeds E C π) : Source E (P ∘ π) :=
  ⟨h.d.pull e,h.a.pull e,h.v.pull e,h.shift.pull e,h.left.pull e,h.right.pull e,h.target.pull e⟩

theorem len (h : Source C P) : Width C (fun x => (P x).len) :=
  h.d.right (Nat.log 2 p)

theorem phases (h : Source C P) : NatFast C (fun x => (P x).phases) :=
  pass_card b h.d h.a

theorem for_pass (h : Source C P) (hb : 0 < b.batches)
    {j z : X → ℕ} (hj : ∀ x, j x ≤ (P x).len) (read : NatFast C j) (hz : NatFast C z) :
    Feed C (fun x => (P x).atOrdinal hb (hj x) (z x)) := by
  obtain ⟨mask,orig,idx,tags⟩ := slots_fast (b:=b) hb h.d h.a hj read hz
  exact ⟨h.d,h.v,orig,mask,prepared_blocks h.a h.len idx tags h.shift mask,h.left,h.right,h.target⟩

theorem extent (h : Source C P) {j : X → ℕ} (hj : ∀ x, j x ≤ (P x).len) (read : NatFast C j) :
    NatFast C (fun x => (P x).extent (j x)) :=
  ((read.fixedPower (h.len.short.of_le hj) 2).sub (NatFast.const C 1)).mul h.phases

end Source

abbrev Visit (P : X → Panel α b) :=
  Σ x, Σ j : Fin ((P x).len+1), Fin ((P x).extent j.val)

def session (C : Context X) (P : X → Panel α b) : Context (Visit P) where
  n y := C.n y.1
  first := C.first
  fence y := C.fence y.1
  ready y D m := C.ready y.1 D m ∧ 8 ≤ D.length ∧ D.input 6 = y.2.1.val ∧ D.input 7 = y.2.2.val
  stable h e := ⟨C.stable h.1 e,h.2⟩

omit [Fact p.Prime] in
theorem session_down (C : Context X) (P : X → Panel α b) :
    Embeds (session C P) C Sigma.fst :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩

omit [Fact p.Prime] in
theorem session_ind (P : X → Panel α b) (h : Independent C) :
    Independent (session C P) :=
  fun k => ⟨h k.1,k.2⟩

def choice (hb : 0 < b.batches) (P : X → Panel α b) (y : Visit P) :=
  (P y.1).atOrdinal hb (Nat.le_of_lt_succ y.2.1.isLt) y.2.2.val

omit [Fact p.Prime] in
theorem session_feed (h : Source C P) (hb : 0 < b.batches) :
    Feed (session C P) (choice hb P) := by
  have r := h.pull (session_down C P)
  have read : NatFast (session C P) (fun y => y.2.1.val) :=
    NatFast.port (NatFast.const _ 6) (fun g => ⟨by have := g.2.1;omega,g.2.2.1⟩)
      (r.len.read.word.of_le (fun y => Nat.le_of_lt_succ y.2.1.isLt))
  have level := r.extent (fun y => Nat.le_of_lt_succ y.2.1.isLt) read
  have pos : NatFast (session C P) (fun y => y.2.2.val) :=
    NatFast.port (NatFast.const _ 7) (fun g => ⟨by have := g.2.1;omega,g.2.2.2⟩)
      (level.word.of_le (fun y => y.2.2.isLt.le))
  exact r.for_pass hb (fun y => Nat.le_of_lt_succ y.2.1.isLt) read pos

end Word3.Probe.Link

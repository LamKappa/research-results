import Word3.LinkSample

/-! A source array supports indexed reads of its four fields. Indices
are positions in the ordered physical array. Under these reads the
machine computes the row counts and the subords for both dictionaries. -/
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
variable {Y : Type} {E : Context Y} {π : Y → X} {s : X → Sample α b}

structure Reads (C : Context X) {p k : ℕ} {a d v : X → ℕ}
    (size : X → ℕ) (data : (x : X) → ℕ → Payload p (d x) k (a x) (v x)) : Prop where
  count : NatFast C size
  get : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < size (π y)) →
      FieldReads E (a:=a ∘ π) (d:=d ∘ π) (v:=v ∘ π) (fun y => data (π y) (j y))

structure Feed (C : Context X) (s : X → Sample α b) : Prop where
  d : Width C (fun x => (s x).d)
  v : Width C (fun x => (s x).v)
  orig : Series C (fun x => (s x).τ)
  mask : Series C (fun x => (s x).g)
  blocks : Blocks C (a:=fun x => (s x).a) (n:=fun x => ell p (s x).d)
    b (fun x => (s x).ids) (fun x => (s x).R) (fun x => (s x).g) (fun x => (s x).t)
  left : Reads C (k:=k) (a:=fun x => (s x).a) (d:=fun x => (s x).d) (v:=fun x => (s x).v)
    (fun x => (s x).L.left.card) (fun x => (s x).L.x ∘ (s x).ξ)
  right : Reads C (k:=k) (a:=fun x => (s x).a) (d:=fun x => (s x).d) (v:=fun x => (s x).v)
    (fun x => (s x).rightN) (fun x => (s x).L.y ∘ (s x).η)
  target : Reads C (k:=k) (a:=fun x => (s x).a) (d:=fun x => (s x).d) (v:=fun x => (s x).v)
    (fun x => (s x).L.target.card) (fun x => (s x).L.z ∘ (s x).ζ)

omit [Fact p.Prime] in
theorem Reads.pull {v size : X → ℕ}
    {data : (x : X) → ℕ → Payload p (d x) k (a x) (v x)}
    (h : Reads C size data) (e : Embeds E C π) :
    Reads E (a:=a ∘ π) (d:=d ∘ π) (v:=v ∘ π)
      (size ∘ π) (fun y => data (π y)) :=
  ⟨e.nat h.count, fun i => h.get (e.chain i)⟩

omit [Fact p.Prime] in
theorem Feed.pull (h : Feed C s) (e : Embeds E C π) : Feed E (s ∘ π) :=
  ⟨h.d.pull e,h.v.pull e,h.orig.pull e,h.mask.pull e,h.blocks.pull e,
    h.left.pull e,h.right.pull e,h.target.pull e⟩

namespace Feed
variable (h : Feed C s)
include h

omit [Fact p.Prime] in
theorem ell_width : Width C (fun x => ell p (s x).d) := h.d.right (Nat.log 2 p)

omit [Fact p.Prime] in
theorem static : NatFast C (fun x => Fintype.card (Probe.Static (s x).g)) :=
  static_size h.ell_width h.mask

omit [Fact p.Prime] in
theorem toggle : NatFast C (fun x => Fintype.card (Toggle (s x).g)) :=
  toggle_size h.ell_width h.mask

omit [Fact p.Prime] in
theorem free : NatFast C (fun x => Fintype.card (s x).U) :=
  free_size b.design h.blocks.width h.blocks.shifts h.blocks.tags

omit [Fact p.Prime] in
theorem factor : NatFast C (fun x => Fintype.card (Toggle (s x).g × (s x).U)) :=
  (h.toggle.mul h.free).change fun _ => by rw [Fintype.card_prod]

omit [Fact p.Prime] in
theorem targets : NatFast C (fun x => (s x).requestsN) :=
  (h.target.count.mul h.static).change fun x => (s x).sizeTarget.symm

omit [Fact p.Prime] in
theorem tickets : NatFast C (fun x => (s x).ticketsN) :=
  (h.left.count.mul h.factor).change fun x => (s x).sizeLeft.symm

theorem radixR : NatFast C (fun x => (s x).r.radix) :=
  (h.d.capacity p).mul ((NatFast.const C 2).mul
    ((NatFast.const C 2).mul (h.blocks.width.capacity ((2^4)^(192632*k)))))

theorem radixL : NatFast C (fun x => (s x).l.radix) :=
  let cf := (sliceCode p (242560*k)).pair (sliceCode p (71104*k))
  let cb := (sliceCode p (39328*k)).pair (sliceCode p (143200*k))
  ((h.d.capacity p).mul (h.blocks.width.capacity cf.radix)).mul
    ((h.blocks.width.capacity cb.radix).mul (h.v.capacity p))

theorem depthR : Width C (fun x => (s x).r.width) :=
  Width.clog h.radixR (by decide : 2 ≤ 2)

theorem depthL : Width C (fun x => (s x).l.width) :=
  Width.clog h.radixL (by decide : 2 ≤ 2)

end Feed
end Word3.Probe.Link

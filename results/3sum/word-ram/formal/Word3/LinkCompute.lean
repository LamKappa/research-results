import Word3.LinkOrdinal

/-! Uniform key, acceptance and destination programs on actual
positions. The indices can be produced in any extending context, so
the same statements apply under all three nested loops. -/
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
variable {i j e : X → ℕ}

local notation "LanesAt" => (fun x => (Sample.L (s x)))
local notation "aa" => (fun x => (Sample.a (s x)))
local notation "dd" => (fun x => (Sample.d (s x)))
local notation "vv" => (fun x => (Sample.v (s x)))
local notation "nn" => (fun x => ell p (Sample.d (s x)))

namespace Feed
variable (h : Feed C s)
include h

theorem offer (hj : NatFast C j) (hv : ∀ x, j x < (s x).rightN) :
    NatFast C (fun x => (s x).rightWord (j x)) :=
  offer_fast (L:=LanesAt) h.blocks h.d (fun x => (s x).η (j x)) (h.readB hj hv)

theorem ask (hi : NatFast C i) (hv : ∀ x, i x < (s x).requestsN) :
    NatFast C (fun x => (s x).queryWord (i x)) :=
  ask_fast (L:=LanesAt) h.blocks h.d (fun x => (s x).req (i x))
    (h.readC hi hv) h.orig h.mask (h.static_word hi)

theorem store (he : NatFast C e) (hv : ∀ x, e x < (s x).ticketsN) :
    NatFast C (fun x => (s x).leftWord (e x)) :=
  ticket_fast (L:=LanesAt) h.blocks h.d h.v (fun x => (s x).left (e x))
    (h.readA he hv) (h.toggle_word he) (h.loose_word he)

theorem find (hi : NatFast C i) (hi' : ∀ x, i x < (s x).requestsN)
    (hj : NatFast C j) (hj' : ∀ x, j x < (s x).rightN) :
    NatFast C (fun x => (s x).findWord (i x) (j x)) :=
  known_fast (L:=LanesAt) h.blocks h.d h.v (fun x => (s x).q (i x) (j x))
    (h.readC hi hi') (h.readB hj hj') h.orig (h.static_word hi)

theorem check (hi : NatFast C i) (hi' : ∀ x, i x < (s x).requestsN)
    (hj : NatFast C j) (hj' : ∀ x, j x < (s x).rightN)
    (he : NatFast C e) (he' : ∀ x, e x < (s x).ticketsN) :
    Series C (N:=dd) (fun x => ((s x).dest (i x) (j x) (e x)).2.1) ∧
    Series C (N:=aa) (fun x => ((s x).dest (i x) (j x) (e x)).2.2) ∧
    Tests C (fun x => (s x).accept (i x) (j x) (e x)) :=
  verify_fast (L:=LanesAt) (fun x => (s x).ret (i x) (j x) (e x))
    h.blocks h.d h.v (h.readC hi hi') (h.readB hj hj') (h.readA he he')
    h.orig h.mask (h.static_word hi) (h.toggle_word he) (h.loose_word he)

end Feed
end Word3.Probe.Link

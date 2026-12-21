import Word3.LinkFeed

/-! Recovering the exact physical row and variable-size completion
from the record number stored in a cursor. Empty source arrays never
require an index to be read. -/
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

namespace Sample

omit [Fact p.Prime] in
theorem count_static (s : Sample α b) : 0 < Fintype.card (Probe.Static s.g) :=
  by rw [static_count];exact Nat.pow_pos (by decide)

omit [Fact p.Prime] in
theorem count_free (s : Sample α b) : 0 < Fintype.card s.U :=
  by unfold Sample.U;rw [free_count];exact Nat.pow_pos (by decide)

omit [Fact p.Prime] in
theorem count_suffix (s : Sample α b) : 0 < Fintype.card (Toggle s.g × s.U) :=
  by rw [Fintype.card_prod,toggle_count];exact Nat.mul_pos (Nat.pow_pos (by decide)) s.count_free

def firstA (s : Sample α b) (i : ℕ) := i / Fintype.card (Toggle s.g × s.U)
def firstC (s : Sample α b) (i : ℕ) := i / Fintype.card (Probe.Static s.g)

omit [Fact p.Prime] in
theorem validA (s : Sample α b) {e : ℕ} (he : e < s.ticketsN) :
    s.firstA e < s.L.left.card :=
  (Nat.div_lt_iff_lt_mul s.count_suffix).mpr (s.sizeLeft ▸ he)

omit [Fact p.Prime] in
theorem validC (s : Sample α b) {i : ℕ} (hi : i < s.requestsN) :
    s.firstC i < s.L.target.card :=
  (Nat.div_lt_iff_lt_mul s.count_static).mpr (s.sizeTarget ▸ hi)

end Sample

namespace Feed
variable (h : Feed C s)
include h
omit [Fact p.Prime]

theorem readB (hj : NatFast C j) (hv : ∀ x, j x < (s x).rightN) :
    FieldReads C (a:=aa) (d:=dd) (v:=vv) (fun x => (s x).L.y ((s x).η (j x))) :=
  h.right.get C.self j hj hv

theorem readA (he : NatFast C e) (hv : ∀ x, e x < (s x).ticketsN) :
    FieldReads C (a:=aa) (d:=dd) (v:=vv) (fun x => (s x).L.x ((s x).left (e x)).1) :=
  h.left.get C.self _ (he.div h.factor) (fun x => (s x).validA (hv x))

theorem readC (hi : NatFast C i) (hv : ∀ x, i x < (s x).requestsN) :
    FieldReads C (a:=aa) (d:=dd) (v:=vv) (fun x => (s x).L.z ((s x).req (i x)).1) :=
  h.target.get C.self _ (hi.div h.static) (fun x => (s x).validC (hv x))

theorem static_word (hi : NatFast C i) :
    Series C (N:=nn) (fun x => fixedBits (s x).g ((s x).req (i x)).2) :=
  static_series h.ell_width h.mask (hi.mod h.static (fun x => (s x).count_static))

theorem toggle_word (he : NatFast C e) :
    Series C (N:=nn) (fun x => freeBits (s x).g ((s x).left (e x)).2.1) :=
  toggle_series h.ell_width h.mask
    ((he.mod h.factor (fun x => (s x).count_suffix)).div h.free)

theorem loose_word (he : NatFast C e) :
    Series C (N:=aa) (fun x => Loose b.design (s x).R (s x).g (s x).t ((s x).left (e x)).2.2) :=
  free_series b.design h.blocks.width h.blocks.shifts h.blocks.tags
    ((he.mod h.factor (fun x => (s x).count_suffix)).mod h.free (fun x => (s x).count_free))

end Feed
end Word3.Probe.Link

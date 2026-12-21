import Word3.LinkBlock

/-! Both mismatch flags are computed at the individual block and then
conjoined, including on empty products. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys

variable {G T H A J : Type}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  {b : Block G T H (A × J) A k}
  {ids : (x : X) → Fin (a x) → Fin b.batches}
  {R : (x : X) → Shifts.Rows (Fin (a x)) (n x) k}
  {g : (x : X) → Binary (n x)} {t : (x : X) → Fin (a x) → Tag k}
  {q : (x : X) → Row (Fin (a x)) T H A J} {v : (x : X) → Hi (Fin (a x)) H A}
  {u : (x : X) → FreeStrings b.design (R x) (g x) (t x)}

omit [Fintype T] [Fintype J] in
theorem row_gate (q0 : Series C (N:=a) (fun x => (q x).1))
    (q1 : Series C (N:=a) (fun x => (q x).2)) (h : Blocks C b ids R g t) :
    Tests C (fun x => rowEligible p b (ids x) (t x) (q x)) := by
  have e := h.idx.pair (h.tags.pair (q0.pair q1))
  exact (every e h.width (fun z =>
    z.2.2.2.1 - (b.offset z.1).1 = b.tag z.2.1 ∧
    ((z.2.2.1.1,z.2.2.1.2,z.2.2.2.2) - (b.offset z.1).2.1) ∈
      sideImage p b.common b.row false (b.design.2 z.2.1))).change fun _ => Iff.rfl

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J] [Module (ZMod p) J] in
theorem src_gate (h0 : Series C v) (h : Blocks C b ids R g t) :
    Tests C (fun x => srcEligible p b (ids x) (R x) (g x) (t x) (v x)) := by
  have e := h.read.pair h0
  exact (every e h.width (fun z =>
    -z.2 - (b.offset z.1.1).2.2 ∈ sideImage p b.common b.src true
      (b.design.2 (z.1.2.1+z.1.2.2.2)))).change fun _ => Iff.rfl

end Word3.Probe.Link

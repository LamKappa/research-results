import Word3.LinkKeys

/-! Realizing the first-cover condition, all provider predicates and
the re-read of the complete free word. These checks run separately
for every returned tuple. -/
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

variable {z : (x : X) → Fin (a x) → Mark G k}
    {m : (x : X) → Tape (Fin (a x)) T H A J}

omit [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] in
theorem entries_eval (i : Series C ids) (hz : Series C z) :
    Series C (N:=a) (fun x => Phys.entries p b (ids x) (z x)) :=
  i.zip hz (decode p b)

omit [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A] in
theorem advance_eval (h : Blocks C b ids R g t) (hz : Series C z) :
    Series C (N:=a) (fun x => advance b (R x) (g x) (z x)) :=
  h.shifts.zip hz (fun r j => (j.1+r.2,move b.design.1 r.1 j.2))

omit [Fintype T] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] in
theorem active_eval (w : Width C a) (hz : Series C z) :
    Tests C (fun x => Active p b (z x)) :=
  (every hz w (provider p b)).change fun _ => Iff.rfl

omit [Fintype T] in
theorem at_eval (w : Width C a) (i : Series C ids) (hz : Series C z) (hm : Series C m) :
    Tests C (fun x => At p b (m x) (ids x) (z x)) :=
  (every ((i.pair hz).pair hm) w (fun q => receiver p b q.1.1 q.2 ∧ provider p b q.1.2 ∧
    decode p b q.1.1 q.1.2 = q.2)).change fun _ => Iff.rfl

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A] in
theorem loose_eval (h : Blocks C b ids R g t)
    (hf : Series C (N:=a) (fun x => Loose b.design (R x) (g x) (t x) (u x)))
    (hz : Series C z) :
    Tests C (fun x => ∀ i j, u x i j = (z x i).2 j.val.1 j.val.2) := by
  let pred := fun s : Piece b × Word G × Mark G k =>
    let r := displacement b.design s.1.2.2.1
    let old := b.design.2 s.1.2.1
    let next := b.design.2 (s.1.2.1+s.1.2.2.2)
    ∀ i : ↥(moved old r \ source next), s.2.1 i.val.1 i.val.2 = s.2.2.2 i.val.1 i.val.2
  apply (every (h.read.pair (hf.pair hz)) h.width pred).change
  intro x
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  exact iff_of_eq (congrArg (fun b => b = (z x i).2 j.val.1 j.val.2)
    (show Loose b.design (R x) (g x) (t x) (u x) i j.val.1 j.val.2 = u x i j from
      dite_eq_left j.property))

omit [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J] in
theorem frame_eval (hq : Series C (N:=a) (fun x => (q x).1))
    (hd : Series C (N:=a) (fun x => (q x).2)) (hv : Series C v) :
    Series C (N:=a) (fun x => frame (q x).1 (q x).2 (v x)) :=
  (hq.pair hd).zip hv (fun y e => (y.2.1,(y.1.1,y.1.2,y.2.2),e-y.1))

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J] in
theorem first_eval (hm : Series C m) :
    Series C (N:=a) (fun x => Phys.first (m x)) :=
  hm.map (fun y => (y.2.1.1,y.2.1.2.1) + y.2.2)

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A] in
theorem provider_band (hm : Series C m) :
    Series C (N:=a) (fun x => (Phys.row (m x)).2) :=
  hm.map (fun y => (y.1,y.2.1.2.2))

end Word3.Probe.Link

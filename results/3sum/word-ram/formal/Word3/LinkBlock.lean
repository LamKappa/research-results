import Word3.LinkDirect
import Word3.ShiftAccess

/-! One fixed alphabet symbol per block. The block count, row lengths
and displacement inputs remain machine quantities. -/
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
  [Fintype G] 
  {b : Block G T H (A × J) A k}
  {ids : (x : X) → Fin (a x) → Fin b.batches}
  {R : (x : X) → Shifts.Rows (Fin (a x)) (n x) k}
  {g : (x : X) → Binary (n x)} {t : (x : X) → Fin (a x) → Tag k}
  {q : (x : X) → Row (Fin (a x)) T H A J} {v : (x : X) → Hi (Fin (a x)) H A}


def unitShift (s : Shift k) : Shifts.Rows Unit 1 k := fun _ _ => s

@[simp] theorem unit_action (s : Shift k) :
    action (unitShift s) (1 : Binary 1) () = s := by
  change (∑ i : Fin 1, (1 : ZMod 2) • s) = s
  simp

abbrev Piece (b : Block G T H (A × J) A k) := Fin b.batches × Tag k × Shift k

structure Blocks (C : Context X) {n a : X → ℕ}
    (b : Block G T H (A × J) A k)
    (ids : (x : X) → Fin (a x) → Fin b.batches)
    (R : (x : X) → Shifts.Rows (Fin (a x)) (n x) k)
    (g : (x : X) → Binary (n x)) (t : (x : X) → Fin (a x) → Tag k) : Prop where
  width : Width C a
  idx : Series C ids
  tags : Series C t
  shifts : Series C (N:=a) (fun x => action (R x) (g x))

theorem prepared_blocks (w : Width C a) (z : Width C n) (i : Series C ids)
    (h : Series C t) (r : Schedule.Access C R) (g0 : Series C g) :
    Blocks C b ids R g t := ⟨w,i,h,r.action z g0⟩

theorem Blocks.read (h : Blocks C b ids R g t) : Series C (N:=a)
    (fun x i => ((ids x i,t x i,action (R x) (g x) i) : Piece b)) :=
  h.idx.pair (h.tags.pair h.shifts)

theorem Blocks.pull {Y : Type} {E : Context Y} {π : Y → X}
    (h : Blocks C b ids R g t) (e : Embeds E C π) :
    Blocks E (a:=a ∘ π) (n:=n ∘ π) b (fun y => ids (π y)) (fun y => R (π y))
      (fun y => g (π y)) (fun y => t (π y)) :=
  ⟨h.width.pull e,h.idx.pull e,h.tags.pull e,h.shifts.pull e⟩

variable
  [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]

def rowWord (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) J] (b : Block G T H (A × J) A k) (s : Piece b)
    (data : (H × A) × (T × J)) :=
  (rowKey p b (fun _ : Unit => s.1) (unitShift s.2.2) 1 (fun _ => s.2.1)
    (fun _ => data.1,fun _ => data.2)).2.2 ()

def srcWord (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) J] (b : Block G T H (A × J) A k) (s : Piece b) (data : H × A) :=
  (srcKey p b (fun _ : Unit => s.1) (unitShift s.2.2) 1 (fun _ => s.2.1)
    (fun _ => data)).2.2 ()

omit [Fintype T] [Fintype J] [DecidableEq T] in
theorem row_word (q0 : Series C (N:=a) (fun x => (q x).1))
    (q1 : Series C (N:=a) (fun x => (q x).2)) (h : Blocks C b ids R g t) :
    Series C (N:=a) (fun x => (rowKey p b (ids x) (R x) (g x) (t x) (q x)).2.2) := by
  apply (h.read.zip (q0.pair q1) (rowWord p b)).change
  intro x
  funext i
  dsimp only [rowWord,rowKey,offset,newLayout]
  rw [unit_action]
  rfl

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq J] [DecidableEq T] [AddCommGroup T] in
theorem src_word (h0 : Series C v) (h : Blocks C b ids R g t) :
    Series C (N:=a) (fun x => (srcKey p b (ids x) (R x) (g x) (t x) (v x)).2.2) := by
  apply (h.read.zip h0 (srcWord p b)).change
  intro x
  funext i
  dsimp only [srcWord,srcKey,offset,newLayout,srcInverse]
  rw [unit_action]
  rfl

end Word3.Probe.Link

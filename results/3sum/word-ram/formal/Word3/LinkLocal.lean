import Word3.LinkBlock

/-! A fixed physical block can be evaluated by a finite map. Its data
are the batch index, tag, applied shift, high and band values, right
source, and an optional padded free word. -/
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

abbrev Loose {a n : ℕ} (D : Design G k) (R : Shifts.Rows (Fin a) n k)
    (g : Binary n) (t : Fin a → Tag k) (u : FreeStrings D R g t)
    (i : Fin a) :=
  looseWord (oldLayout D t i) (newLayout D R g t i) (offset D R g i) (u i)

def restoreBlock (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) J] (b : Block G T H (A × J) A k) (s : Piece b)
    (x : (H × A) × (T × J)) (y : H × A) (w : Word G) : Word G :=
  let u := b.design.2 s.2.1
  let v := b.design.2 (s.2.1 + s.2.2.2)
  let r := displacement b.design s.2.2.1
  let input := (((x.1.1,x.1.2,x.2.2) - (b.offset s.1).2.1),-y - (b.offset s.1).2.2)
  let obs := views p b.common b.row b.src u v r input
  Function.curry (merge (moved u r) (source v) obs.1 obs.2 (fun z => w z.val.1 z.val.2))

def advanceBlock (b : Block G T H (A × J) A k) (s : Piece b) (x : Word G) :=
  (s.2.1 + s.2.2.2,move b.design.1 s.2.2.1 x)

def fixedBlock (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) J] (b : Block G T H (A × J) A k) (s : Piece b)
    (x : (H × A) × (T × J)) (y : H × A) : (H × A) × (T × J) :=
  let w := restoreBlock p b s x y (fun _ _ => false)
  let v := Orbit.encode p b.common b.row false (b.design.2 (s.2.1 + s.2.2.2)) w +
      (b.offset s.1).2.1
  (((v.1,v.2.1) - y),(b.tag (s.2.1+s.2.2.2) + (b.offset s.1).1,v.2.2))

def extraBlock (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) J] (b : Block G T H (A × J) A k) (w : Word G) :
    (H × A) × (T × J) :=
  let v := maps p b.common b.row (vector p w)
  ((v.1,v.2.1),(0,v.2.2))


omit [DecidableEq T] in
theorem fixed_evaluation (hq : Series C (N:=a) (fun x => (q x).1))
    (hd : Series C (N:=a) (fun x => (q x).2)) (hv : Series C v)
    (h : Blocks C b ids R g t) :
    Series C (N:=a) (fun x i =>
      (((adapter p b (ids x) (R x) (g x) (t x)).fixed (q x) (v x)).1 i,
       ((adapter p b (ids x) (R x) (g x) (t x)).fixed (q x) (v x)).2 i)) :=
  (h.read.pair ((hq.pair hd).pair hv)).map
    (fun z => fixedBlock p b z.1 z.2.1 z.2.2)

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] in
theorem extra_evaluation (hf : Series C (N:=a)
    (fun x => Loose b.design (R x) (g x) (t x) (u x))) :
    Series C (N:=a) (fun x i =>
      ((extra p b (R x) (g x) (t x) (u x)).1 i,
       (extra p b (R x) (g x) (t x) (u x)).2 i)) :=
  hf.map (extraBlock p b)

omit [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] in
theorem prev_word (hq : Series C (N:=a) (fun x => (q x).1))
    (hd : Series C (N:=a) (fun x => (q x).2)) (hv : Series C v)
    (h : Blocks C b ids R g t)
    (hf : Series C (N:=a) (fun x => Loose b.design (R x) (g x) (t x) (u x))) :
    Series C (N:=a) (fun x => previous p b (ids x) (R x) (g x) (t x) (q x) (v x) (u x)) := by
  have e := (h.read.pair ((hq.pair hd).pair (hv.pair hf))).map
    (fun z => (z.1.2.1,move b.design.1 z.1.2.2.1
      (restoreBlock p b z.1 z.2.1 z.2.2.1 z.2.2.2)))
  apply e.change
  intro x
  have hu : (fun i (r : ↥(moved (oldLayout b.design (t x) i) (offset b.design (R x) (g x) i) \
      source (newLayout b.design (R x) (g x) (t x) i))) =>
      Loose b.design (R x) (g x) (t x) (u x) i r.val.1 r.val.2) = u x := by
    funext i r
    exact dite_eq_left r.property
  change previous p b (ids x) (R x) (g x) (t x) (q x) (v x)
    (fun i r => Loose b.design (R x) (g x) (t x) (u x) i r.val.1 r.val.2) = _
  rw [hu]

end Word3.Probe.Link

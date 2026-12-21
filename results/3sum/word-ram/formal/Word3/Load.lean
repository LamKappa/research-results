import Word3.Serial
import Word3.Blocks

/-! An address fixes the common header, the unmerged representative
and the Walsh label. Validity is tested on providers, not just first
receivers. Translation affects where we place input rows, not the
scalar kernel. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Orbit
open Finset
open scoped Classical

variable {G T H A J : Type} [Fintype G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
variable [DecidableEq G] [DecidableEq T] [DecidableEq H] [DecidableEq A] [DecidableEq J]
variable [AddCommGroup T] [AddCommGroup H] [AddCommGroup A] [AddCommGroup J]
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
variable {k : ℕ}

abbrev Frame (T H A J : Type) := Numeric T H (A × J) A
abbrev Site (H : Type) (p k : ℕ) := H × Fin (repMax p k) × Label k
abbrev Value (H A : Type) := H × A
abbrev Low (T J : Type) := T × J

def req (x : Frame T H A J) : Value H A :=
  (x.2.1.1,x.2.1.2.1) + x.2.2

def sndKey (x : Frame T H A J) := x.2.2

def dest (x : Frame T H A J) : Low T J :=
  (x.1,x.2.1.2.2)

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J]
     [DecidableEq T] [DecidableEq H] [DecidableEq A] [DecidableEq J] in
theorem req_add (x y : Frame T H A J) : req (x+y) = req x + req y := by
  unfold req
  ext <;> simp <;> abel

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J]
     [DecidableEq T] [DecidableEq H] [DecidableEq A] [DecidableEq J] in
theorem dest_add (x y : Frame T H A J) : dest (x+y) = dest x + dest y := rfl

def targetFrame (r : Value H A) (d : Low T J) (u : Value H A) : Frame T H A J :=
  (d.1, (r.1,r.2,d.2),u)

variable {b : Block G T H (A × J) A k}

def localData (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
    (b : Block G T H (A × J) A k) (z : Mark G k) : Frame T H A J :=
  (b.tag z.1,payload p b.common b.row b.src (b.design.2 z.1) z.2)

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq G]
    [DecidableEq T] [DecidableEq H] [DecidableEq A] [DecidableEq J] [AddCommGroup T] in
theorem req_header (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
    (b : Block G T H (A × J) A k) (z : Mark G k) :
    (req (localData p b z)).1 = headOf p b z := by
  rw [headOf,header_split p b.common (b.design.2 z.1)]
  rfl

def atom (x : Frame T H A J) := ((req x).2, sndKey x, dest x)

def feeds (L : Serial p b) (h : H) (o : Fin (repMax p k)) (a : A) (u : Value H A)
    (s : Label k) (d : Low T J) : Prop :=
  ∃ z, provider p b z ∧ key L z = (h,o,s) ∧ atom (localData p b z) = (a,u,d)

def kernel (L : Serial p b) :
    Contraction.Aux H (Fin (repMax p k)) A (Value H A) (Label k) (Low T J) :=
  fun h o a u s d => if feeds L h o a u s d then 1 else 0

omit [Fintype T] [DecidableEq T] [DecidableEq A] [DecidableEq J] [AddCommGroup T] in
theorem decode_one (L : Serial p b) (z : Mark G k) (hz : provider p b z) (a : A)
    (u : Value H A) (v : Low T J) :
    feeds L (headOf p b z) (serial L z) a u (label b z) v ↔
      atom (localData p b z) = (a,u,v) := by
  constructor
  · rintro ⟨z',hz',he,h⟩
    rwa [serial_inj L hz' hz he] at h
  · exact fun h => ⟨z,hz,rfl,h⟩

end Word3.Orbit

import BOne.FindRows

/- Adapted from Word3/ResolvePass.lean in W1 for the B1 integer design. -/

/-! One real carry computation from the delivered projection, the
    decoded high arrays, and the original dictionaries. The work area
    can be reused by the next carry. Only the four-word records survive. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

variable {W R : X → ℕ}

def slot (R c i : ℕ) := R + 4*c*i
def past (R c d : ℕ) := R + 4*c*2^d
def finalSize (R c d : ℕ) := past R c d + 4*c+6

theorem fits_past {R c i d : ℕ} (hi : i < 2^d) :
    slot R c i + 4*c ≤ past R c d := by
  rw [slot,past,Nat.add_assoc]
  have h := Nat.mul_le_mul_left (4*c) hi
  rw [Nat.mul_succ] at h
  exact Nat.add_le_add_left h _

namespace View
variable (v : View T w)
def here (R : ℕ) := slot R v.inst.c (Columns.carryWord v.q)
def elapsed := 4*v.n+4*v.inst.c*(v.price+1)

theorem bound (R : ℕ) :
    R ≤ v.here R ∧ v.here R + 4*v.inst.c ≤ past R v.inst.c v.d :=
  ⟨Nat.le_add_right ..,fits_past (Numbering.patterns _ v.q).isLt⟩

end View

def Protected (C : Context X) (V : X → View T w) (W R : X → ℕ) (x : X) (r y : Store) :=
  ∀ j ≥ 17, j < C.first ∨ C.fence x ≤ j →
    j < W x ∨ stop (W x) (C.n x) ≤ j →
    j < (V x).here (R x) ∨ (V x).here (R x) + 4*(V x).inst.c ≤ j → y j = r j

def Done (C : Context X) (V : X → View T w) (W R : X → ℕ) : Goal X :=
  fun x D r y => C.ready x D y ∧ Protected C V W R x r y ∧
    Rows (V x).result ((V x).here (R x)) y

namespace Build
variable (b : Build C V W)
include b

theorem here (hR : NatFast C R) : NatFast C (fun x => (V x).here (R x)) :=
  hR.add (((NatFast.const C 4).mul b.data.raw.target).mul b.data.carry)

theorem row_free (g : Fill.Free C (fun x => (V x).here (R x)) (fun x => 4*(V x).inst.c))
    (h : ∀ x, Stream.Far (W x) ((V x).here (R x)) (words (C.n x)) (4*(V x).inst.c)) :
    Fill.Free b.prepared (fun x => (V x).here (R x)) (fun x => 4*(V x).inst.c) := by
  refine ⟨fun r => g.place r.1,?_⟩
  intro x D r y hr e
  have ha := h x
  unfold Stream.Far at ha
  refine ⟨g.keep hr.1 e,b.stable hr.2 ?_⟩
  intro i hi hk
  simp only [stop_eq] at hk
  exact e i (by omega)

theorem pass (hR : NatFast C R)
    (g : Fill.Free C (fun x => (V x).here (R x)) (fun x => 4*(V x).inst.c))
    (h : ∀ x, Stream.Far (W x) ((V x).here (R x)) (words (C.n x)) (4*(V x).inst.c)) :
    Does C (fun x => (V x).elapsed) (Done C V W R) := by
  have scan : RowScan b.prepared (fun x => (V x).price) (fun x => (V x).inst.c)
      (fun x => (V x).result) := by
    intro Y E π e j hj
    exact (b.complete.pull e).scan (j:=j) hj
  have hsite : NatFast b.prepared (fun x => (V x).here (R x)) :=
    (b.previous.nat (u:=fun x => (V x).here (R x)) (b.here hR)).change (fun x => by rw [id_eq])
  have out := write (C:=b.prepared) (N:=fun x => (V x).inst.c) (L:=fun x => (V x).price) (B:=fun x => (V x).here (R x)) (f:=fun x => (V x).result) scan hsite
    b.reads.raw.target (b.row_free g h)
  apply Does.widen (L:=fun x => 4*C.n x + 4*(V x).inst.c*((V x).price+1)) _
    (fun x => by rw [b.data.eq];exact le_rfl)
  refine Does.seq b.run out (fun _ => rfl) (fun _ => rfl) (fun _ t => ⟨t.1,t.2.2⟩) ?_
  intro x D r u y _ t o
  exact ⟨o.1.1,fun i hi e f a => (o.2.1 i e a).trans (t.2.1 i hi e f),o.2.2⟩

end Build
end BOne.Resolve

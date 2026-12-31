import BOne.FindEntry
import BOne.FindLedger

/- Adapted from Word3/ResolveBody.lean in W1 for the B1 integer design. -/

/-! At a carry boundary only the current four-word block is replaced.
The frame is useful for both directions of the caller's carry order. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X : Type} {C : Context X} {V : X → View T w} {W R : X → ℕ}

structure Layout (C : Context X) (V : X → View T w) (W R : X → ℕ) : Prop where
  setup : Build C V W
  base : NatFast C R
  bank : Area C R (fun x => dest (V x).u (R x))
  apart : ∀ x, stop (W x) (C.n x) ≤ R x ∨ dest (V x).u (R x) ≤ W x

structure Saved (v : View T w) (R : ℕ) (r y : Store) : Prop where
  current : archive v.u R y v.ordinal
  other : ∀ i, i ≠ v.ordinal → archive v.u R r i → archive v.u R y i

def Committed (C : Context X) (V : X → View T w) (W R : X → ℕ) : Goal X :=
  fun x D r y => C.ready x D y ∧ Protected C V W R x r y ∧ Saved (V x) (R x) r y

theorem Saved.extend {v : View T w} {R : ℕ} {r y : Store} (h : Saved v R r y)
    {i : Fin (carries κ v.u.n)} (g : archive v.u R r i) :
    archive v.u R y i := by
  by_cases e : i = v.ordinal
  · exact e.symm ▸ h.current
  exact h.other i e g

private theorem apart_slots {R c i k j : ℕ} (h : i ≠ k)
    (l : slot R c i ≤ j) (t : j < slot R c i + 4*c) :
    j < slot R c k ∨ slot R c k + 4*c ≤ j := by
  rcases lt_or_gt_of_ne h with h₁|h₂
  · exact .inl (t.trans_le (slot_apart h₁))
  exact .inr ((slot_apart h₂).trans l)

namespace Layout
variable (a : Layout C V W R)
include a

theorem free :
    Fill.Free C (fun x => (V x).here (R x)) (fun x => 4*(V x).inst.c) :=
  (a.bank.sub (F:=fun x => (V x).here (R x)) (G:=fun x => dest (V x).u (R x))
    (fun x => ((V x).bound (R x)).1) (fun _ => le_rfl)).free
      (fun x => ((V x).bound (R x)).2)

theorem far (x : X) :
    Stream.Far (W x) ((V x).here (R x)) (words (C.n x)) (4*(V x).inst.c) := by
  have h := a.apart x
  rw [stop_eq] at h
  exact h.imp (fun l => l.trans ((V x).bound _).1) (fun r => ((V x).bound _).2.trans r)

theorem next {x : X} {r y : Store} (e : Protected C V W R x r y)
    (now : Rows (V x).result ((V x).here (R x)) y) : Saved (V x) (R x) r y := by
  refine ⟨(V x).row_written now,?_⟩
  intro i hi hold
  apply archive_move hold
  intro j hj hk
  have low : R x ≤ j := (Nat.le_add_right ..).trans hj
  have top : j < dest (V x).u (R x) := hk.trans_le
    (fits_past (d:=BOne.Dims.internal κ (V x).u.n) i.isLt)
  have hf := (a.bank.low x).2.trans low
  refine e j ((a.bank.low x).1.trans hf) (.inr hf) ?_ ?_
  · exact (a.apart x).elim (fun h => .inr (h.trans low)) (fun h => .inl (top.trans_le h))
  rw [(V x).address (R x)]
  exact apart_slots (fun h => hi (Fin.ext h)) hj hk

theorem body : Does C (fun x => (V x).elapsed) (Committed C V W R) :=
  (a.setup.pass a.base a.free a.far).imp (fun _ h => ⟨h.1,h.2.1,a.next h.2.1 h.2.2⟩)

end Layout
end BOne.Resolve

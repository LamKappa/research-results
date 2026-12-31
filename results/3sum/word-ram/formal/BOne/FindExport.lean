import BOne.FindLedger
import Word3.ResolveSend

/- Adapted from Word3/ResolveExport.lean in W1 for the B1 integer design. -/

/-! Final all-target scan and a destructive output copy. The source
ends with six expendable fitting words even if no target is present. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X : Type} {C : Context X} {U : X → BOne.Setup.Data T w} {R : X → ℕ}

theorem Rows.answers {x : Instance} {f : Fin x.c → Summary} {B : ℕ} {r y : Store}
    (data : Rows f B r) (ok : ∀ j, Select.row x j (f j).row)
    (copied : ∀ i < 4*x.c, y i = r (B+i)) : x.Answers y := by
  apply Select.serialized_correct (rs:=fun j => (f j).row) ok
  intro j
  have h (i : ℕ) (hi : i < 4) :
      y (4*j.val+i) = AnswerVector.fields (f j).row i := by
    rw [copied _ (by omega),←Nat.add_assoc]
    exact data j i hi
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

def finalTicks (u : BOne.Setup.Data T w) :=
  4*u.inst.c*(carries κ u.n + 1) + 4*u.inst.c

private theorem separate {R c d : ℕ} (h : 6 ≤ R) : 4*c+6 ≤ past R c d := by
  have e := Nat.le_mul_of_pos_right (4*c) (Nat.pow_pos (by decide : 0 < 2) (n:=d))
  unfold past
  omega

attribute [local irreducible] BOne.Size.Parameters.dimension BOne.Size.fixedBase total

theorem Ledger.export_all (a : Ledger C U R)
    (free : Fill.Free C (fun x => dest (U x) (R x)) (fun x => 4*(U x).inst.c))
    (room : ∀ {x D r}, C.ready x D r → 6 ≤ R x ∧ need (U x) (R x) ≤ D.words) :
    Does C (fun x => finalTicks (U x)) (fun x _ _ y => (U x).inst.Answers y) := by
  have first : 2 ≤ C.first := (show 2 ≤ 18 by decide).trans a.source.first
  have send := send_all ((NatFast.const C 4).mul a.count) a.stop first
    (fun h => ⟨(free.place h).1,separate (room h).1,by
      rw [←Nat.add_assoc]
      exact (room h).2⟩)
  have save := write (C:=C) (L:=fun x => carries κ (U x).n)
    (N:=fun x => (U x).inst.c) (B:=fun x => dest (U x) (R x)) (f:=fun x => total (U x))
    a.scan a.stop a.count free
  refine Does.seq save send (fun _ => rfl) (fun _ => rfl) (fun _ h => h.1) ?_
  intro x D r u y _ h g
  exact Rows.answers (x:=(U x).inst) (f:=total (U x)) h.2.2 (total_ok (U x)) g

end BOne.Resolve

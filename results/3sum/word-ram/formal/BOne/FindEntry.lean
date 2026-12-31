import BOne.FindHistory

/- Adapted from Word3/ResolveEntry.lean in W1 for the B1 integer design. -/

/-! The physical answer pointer in a view is irrelevant after its
    contribution has been paid and written to the carry archive. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

namespace View
variable (v : View T w)

def body (u : BOne.Setup.Data T w) (q : Mask u) : Fin u.inst.c → Summary :=
  fun j => part u.inst (BOne.Dims.base κ) (u.n^κ) q j
    (BOne.Seed.tag T u.inst (BOne.Dims.outer p m k u.n) (BOne.Dims.base κ) (u.n^κ) q)

theorem payload : v.result = body v.u v.q := rfl

theorem entry_body (u : BOne.Setup.Data T w) (i : Fin (carries κ u.n)) :
    (entry u i).result =
      body u ((Numbering.patterns (BOne.Dims.internal κ u.n)).symm i) := rfl

attribute [local irreducible] BOne.Size.Parameters.dimension BOne.Size.fixedBase body View.result Numbering.patterns

private theorem byCode (u : BOne.Setup.Data T w) (i : Fin (carries κ u.n)) (q : Mask u)
    (e : (Numbering.patterns (BOne.Dims.internal κ u.n)).symm i = q) :
    (entry u i).result = body u q := by
  rw [entry_body,e]

private theorem pattern (d : ℕ) (q : Carry.Pattern d) :
    (Numbering.patterns d).symm (Numbering.patterns d q) = q :=
  (Numbering.patterns d).symm_apply_apply q

theorem ordinal_ok :
    (Numbering.patterns (BOne.Dims.internal κ v.u.n)).symm v.ordinal = v.q := by
  unfold ordinal
  exact pattern (BOne.Dims.internal κ v.u.n) v.q

theorem archive_of (u : BOne.Setup.Data T w) (i : Fin (carries κ u.n)) (q : Mask u)
    {R : ℕ} {y : Store} (e : (Numbering.patterns (BOne.Dims.internal κ u.n)).symm i = q)
    (h : Rows (body u q) (slot R u.inst.c i.val) y) :
    archive u R y i := by
  unfold archive
  rw [byCode u i q e]
  exact h

theorem address (R : ℕ) : v.here R = slot R v.u.inst.c v.ordinal.val := rfl

theorem row_written {R : ℕ} {y : Store} (h : Rows v.result (v.here R) y) :
    archive v.u R y v.ordinal := by
  rw [v.payload,v.address R] at h
  exact archive_of v.u v.ordinal v.q v.ordinal_ok h

end View
end BOne.Resolve

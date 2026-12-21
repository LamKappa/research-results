import Word3.ResolveHistory

/-! The physical answer pointer in a view is irrelevant after its
    contribution has been paid and written to the carry archive. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace Word3.Resolve
open Ram Probe.Axes Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

namespace View
variable (v : View T w)

def body (u : Prepare.Data T w) (q : Mask u) : Fin u.inst.c → Summary :=
  fun j => part u.inst (Scale.base κ) (u.n^κ) q j
    (Seed.tag T u.inst (Scale.outer m k u.n) (Scale.base κ) (u.n^κ) q)

theorem payload : v.result = body v.u v.q := rfl

theorem entry_body (u : Prepare.Data T w) (i : Fin (carries κ u.n)) :
    (entry u i).result =
      body u ((Numbering.patterns (Scale.internal κ u.n)).symm i) := rfl

attribute [local irreducible] Scale.internal Scale.base body View.result Numbering.patterns

private theorem byCode (u : Prepare.Data T w) (i : Fin (carries κ u.n)) (q : Mask u)
    (e : (Numbering.patterns (Scale.internal κ u.n)).symm i = q) :
    (entry u i).result = body u q := by
  rw [entry_body,e]

private theorem pattern (d : ℕ) (q : Carry.Pattern d) :
    (Numbering.patterns d).symm (Numbering.patterns d q) = q :=
  (Numbering.patterns d).symm_apply_apply q

theorem ordinal_ok :
    (Numbering.patterns (Scale.internal κ v.u.n)).symm v.ordinal = v.q := by
  unfold ordinal
  exact pattern (Scale.internal κ v.u.n) v.q

theorem archive_of (u : Prepare.Data T w) (i : Fin (carries κ u.n)) (q : Mask u)
    {R : ℕ} {y : Store} (e : (Numbering.patterns (Scale.internal κ u.n)).symm i = q)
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
end Word3.Resolve

import BOne.FindBody

/- Adapted from Word3/ResolveSuffix.lean in W1 for the B1 integer design. -/

/-! The physical descending ordinal used by Ram.Tour is exactly the
address of a carry's archive. Earlier work on iteration i may reuse
other arrays provided it retains the already written suffix. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

def located (u : BOne.Setup.Data T w) (i : Fin (carries κ u.n)) (out : ℕ) : View T w :=
  ⟨u,(Numbering.patterns (BOne.Dims.internal κ u.n)).symm i,out⟩

private theorem roundtrip (d : ℕ) (i : Fin (2^d)) :
    Numbering.patterns d ((Numbering.patterns d).symm i) = i :=
  (Numbering.patterns d).apply_symm_apply i

theorem located_ordinal (u : BOne.Setup.Data T w) (i : Fin (carries κ u.n)) (out : ℕ) :
    (located u i out).ordinal = i :=
  roundtrip (BOne.Dims.internal κ u.n) i

theorem located_word (u : BOne.Setup.Data T w) (i : Fin (carries κ u.n)) (out : ℕ) :
    Columns.carryWord (located u i out).q = i.val :=
  congrArg Fin.val (located_ordinal u i out)

def Suffix (u : BOne.Setup.Data T w) (R atIndex : ℕ) (s : Store) : Prop :=
  ∀ i : Fin (carries κ u.n), atIndex ≤ i.val → archive u R s i

namespace Suffix
variable {u : BOne.Setup.Data T w} {R b out : ℕ} {r y : Store}

theorem start (u : BOne.Setup.Data T w) (R : ℕ) (r : Store) :
    Suffix u R (carries κ u.n) r :=
  fun i hi => False.elim (Nat.not_le.mpr i.isLt hi)

theorem move (h : Suffix u R b r) (e : ∀ j, R ≤ j → j < dest u R → y j = r j) :
    Suffix u R b y := by
  intro i hi
  exact archive_move (h i hi) (fun _ a t => e _ ((Nat.le_add_right ..).trans a)
    (t.trans_le (fits_past (d:=BOne.Dims.internal κ u.n) i.isLt)))

theorem next {i : Fin (carries κ u.n)}
    (h : Suffix u R (i.val+1) r) (saved : Saved (located u i out) R r y) :
    Suffix u R i.val y := by
  intro j hj
  rcases eq_or_lt_of_le hj with e|lt
  · have eq : (located u i out).ordinal = j := (located_ordinal u i out).trans (Fin.ext e)
    exact Eq.mp (congrArg (archive u R y) eq) saved.current
  exact saved.extend (h j lt)

theorem finish (h : Suffix u R 0 r) : History u R r := fun i => h i (Nat.zero_le _)

end Suffix
end BOne.Resolve

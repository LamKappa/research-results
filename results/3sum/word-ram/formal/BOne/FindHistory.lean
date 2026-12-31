import BOne.FindBudget

/- Adapted from Word3/ResolveHistory.lean in W1 for the B1 integer design. -/

/-!
One compact four-word summary block per carry pattern. The high and
low work arrays need not survive. Distinct carry indices have disjoint
summary intervals, including when the target list is empty.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

def carries (κ n : ℕ) := 2^BOne.Dims.internal κ n

def entry (u : BOne.Setup.Data T w) (i : Fin (carries κ u.n)) : View T w :=
  ⟨u,(Numbering.patterns (BOne.Dims.internal κ u.n)).symm i,0⟩

def archive (u : BOne.Setup.Data T w) (R : ℕ) (m : Store) (i : Fin (carries κ u.n)) :=
  Rows (entry u i).result (slot R u.inst.c i.val) m

def History (u : BOne.Setup.Data T w) (R : ℕ) (m : Store) :=
  ∀ i, archive u R m i

def total (u : BOne.Setup.Data T w) (j : Fin u.inst.c) :=
  Summary.merge (fun i : Fin (carries κ u.n) => (entry u i).result j)

theorem total_ok (u : BOne.Setup.Data T w) (j : Fin u.inst.c) :
    Select.row u.inst j (total u j).row := by
  have ok := BOne.Dims.size_ok T.cfg u.large u.ok
  have t := BOne.Seed.assembled_consistent T u.inst u.large u.ok j
  exact combined_row u.ok (Nat.zero_lt_of_lt ok.base) ok.big j
    (BOne.Seed.tag T u.inst (d:=BOne.Dims.internal κ u.n) (BOne.Dims.outer p m k u.n) (BOne.Dims.base κ) (u.n^κ))
    t.projection

theorem slot_apart {R c i j : ℕ} (h : i < j) : slot R c i + 4*c ≤ slot R c j := by
  rw [slot,slot,Nat.add_assoc,←Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem archive_move {u : BOne.Setup.Data T w} {R : ℕ} {r y : Store}
    {i : Fin (carries κ u.n)} (h : archive u R r i)
    (e : ∀ j, slot R u.inst.c i.val ≤ j → j < slot R u.inst.c i.val + 4*u.inst.c →
      y j = r j) : archive u R y i :=
  Rows.keep h e

theorem history_move {u : BOne.Setup.Data T w} {R : ℕ} {r y : Store}
    (h : History u R r) (e : ∀ j, R ≤ j → j < past R u.inst.c (BOne.Dims.internal κ u.n) →
      y j = r j) : History u R y := by
  intro i
  apply archive_move (h i)
  intro j hi hj
  exact e j ((Nat.le_add_right ..).trans hi)
    (hj.trans_le (fits_past (d:=BOne.Dims.internal κ u.n) i.isLt))

namespace View
variable (v : View T w)

def ordinal : Fin (carries κ v.u.n) := Numbering.patterns (BOne.Dims.internal κ v.u.n) v.q

end View
end BOne.Resolve

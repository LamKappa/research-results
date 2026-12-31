import BOne.GridToCaller
import BOne.PaidUse

/-! Destination and scratch bands of one evaluated grid.
The user of the scratch space must copy the answer out before
another triple can claim it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
namespace BOne.Window.Board
open Word3 Word3.Ram BOne.Arrays
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
local notation "V" => Board T w U cut
local notation "G" => Grid T w U cut

theorem pool_free (large : minimum p ≤ cut) : Fill.Free G low freeSize := by
  constructor
  · intro b D y h
    exact ⟨(Nat.le_add_right ..).trans b.outside,(b.fits_all large).trans h.enter.space⟩
  · intro b D y z h f
    have l : b.K ≤ b.low := (Nat.le_add_right ..).trans b.outside
    refine ⟨⟨h.enter.source,h.enter.len,h.enter.space,?_⟩,?_⟩
    · exact (f _ (.inl (b.lo.trans l))).trans h.enter.sizeWord
    intro s hs j
    have r := (b.segment s).2.trans (show b.endAt ≤ b.low from Nat.le_add_right ..)
    exact (f _ (.inl ((Nat.add_lt_add_left j.isLt _).trans_le r))).trans (h.contents s hs j)

theorem sheet_free (i : Triple p) (large : minimum p ≤ cut) :
    Fill.Free G (port i) queries := by
  constructor
  · intro b D y h
    have l := (b.segment .lhs).1.trans ((Nat.le_add_right ..).trans (b.after_bank i .lhs))
    exact ⟨(Nat.le_add_right ..).trans l,(b.port_le i).trans ((Nat.le_add_right ..).trans
      ((b.fits_all large).trans h.enter.space))⟩
  · intro b D y z h f
    have l := (b.segment .lhs).1.trans ((Nat.le_add_right ..).trans (b.after_bank i .lhs))
    refine ⟨⟨h.enter.source,h.enter.len,h.enter.space,?_⟩,?_⟩
    · exact (f _ (.inl (b.lo.trans ((Nat.le_add_right ..).trans l)))).trans h.enter.sizeWord
    intro s hs j
    exact (f _ (.inl ((Nat.add_lt_add_left j.isLt _).trans_le (b.after_bank i s)))).trans
      (h.contents s hs j)

end BOne.Window.Board

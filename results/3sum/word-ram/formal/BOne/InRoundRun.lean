import BOne.InDeck

/- Adapted from Word3/RoundRun.lean in the W1 proof. Fixed B1 layout and dimensions. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace BOne.Setup
open Word3
open Ram Source Trie Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Rig κ p m k}
open Carry
variable {Y : Type} {E : Context Y} {π : Y → Data T w}
    {q : (y : Y) → Pattern ((π y).dim)}

theorem separate (π : Y → Data T w)
    (q : (y : Y) → Pattern ((π y).dim)) : Stamp.Separate (headerWords π q) := by
  intro y
  simp only [headerWords,List.map_cons,List.map_nil,regAt,Stamp.atNat,totals,
    Nat.add_comm (header BOne.Size.order),List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil,Nat.add_left_cancel_iff,Nat.add_right_cancel_iff]
  decide

theorem stamped {y D v z} (h : Stamp.Put E (headerWords π q) y D v z) :
    Control (π y) (q y) z := by
  constructor
  · exact h.cells (regAt π 3 (fun y => Rank.Raw.bits (q y))) (by unfold headerWords;exact List.mem_cons_self)
  · exact h.cells (regAt π 4 (fun y => BOne.Size.high m (π y).copies)) (by unfold headerWords;apply List.mem_cons_of_mem;exact List.mem_cons_self)
  · exact h.cells (regAt π 5 (fun y => BOne.Size.middle m (π y).copies)) (by unfold headerWords;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)
  · exact h.cells (regAt π 6 (fun y => BOne.Size.rest m (π y).copies)) (by unfold headerWords;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)
  · exact h.cells (regAt π 7 (fun y => (π y).bits)) (by unfold headerWords;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)
  · exact h.cells (regAt π 13 (fun y => matrix BOne.Size.order (π y).n (π y).inst)) (by unfold headerWords;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)
  · exact h.cells (regAt π 14 (fun y => (π y).cells)) (by unfold headerWords;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)
  · exact h.cells (regAt π 19 (fun y => (π y).copies)) (by unfold headerWords;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)

def Sent (E : Context Y) (π : Y → Data T w)
    (q : (y : Y) → Pattern ((π y).dim)) : Goal Y :=
  fun y D v z => E.ready y D z ∧ Control (π y) (q y) z ∧
    (job (π y) (q y)).Given (Relocate.view (ranks (π y)) z) ∧
    ∀ i, i < E.first ∨ E.fence y ≤ i → ¬gap (π y) i → z i = v i

theorem Round.write (h : Round E π q) : Does E (fun _ => 0) (Sent E π q) := by
  apply (Stamp.run h.widths (separate π q)).imp
  intro y D v z _ hm
  have ready := h.reads.ready hm.ready
  have c := stamped hm
  refine ⟨hm.ready,c,given _ _ ready.2 c,?_⟩
  intro i hi outside
  apply hm.frame _ hi
  intro r hr he
  apply outside
  rw [he]
  have g : totals 3 (π y) ≤ r.place y ∧ r.place y ≤ totals 19 (π y) := by
    simp only [headerWords,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [regAt,Stamp.atNat,totals] <;> omega
  exact ⟨g.1,g.2.trans_lt (header_high _ 19 le_rfl)⟩

end BOne.Setup

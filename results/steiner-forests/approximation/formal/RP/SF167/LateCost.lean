import RP.SF167.Chronology
/-! Generate actual per-class capacity rows from ordinary growth. The two
appearances of a word and all records of the same side are counted as
different occurrences up to the moment they are assigned to physical IDs. -/
namespace R67.Net
noncomputable section
open Finset Submodule Contacts
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T : Finset R} {a b : R → E} {m : R → ℚ}
    {τ : Finset V → ℚ} {lead : Finset V → Mask D}

namespace LateCross
variable (c : g.LateCross P F s Z T a b m τ lead)
include c

theorem low_id {j : R} (hj : j ∈ livePairs T a b G s) :
    g.low F G s a b j ∈ classIDs F s (rows s G) (s (g.lowRep F G s a b j)) := by
  have hi := (c.pair_facts hj).1.1
  exact mem_filter.mpr ⟨hi,(repr_spec (shortRow s G) hi).2.symm⟩

theorem order_price {j : R} (hj : j ∈ livePairs T a b G s) :
    g.classPrice F G s (g.lowRep F G s a b j) ≤
      g.classPrice F G s (g.highRep F G s a b j) := by
  have hx := (c.pair_facts hj).1.1
  have hy := (c.pair_facts hj).2.1
  unfold classPrice lowRep highRep
  simp only [Function.comp_apply]
  rw [classIDs_swap (repr_spec (shortRow s G) hx).2,
    classIDs_swap (repr_spec (shortRow s G) hy).2]
  unfold low high
  split
  next h => exact h
  next h => exact le_of_not_ge h

theorem dues (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    (price : g.Funded P Z A) (sub : T ⊆ A) :
    Dues (livePairs T a b G s) (g.lowRep F G s a b) (g.highRep F G s a b)
      (g.markedReps P F G s lead) (g.classPrice F G s) (fun i => (Z i).len) m := by
  refine ⟨?_,fun _ hj => c.order_price hj,fun _ _ => Stamp.pos _ |>.le,
      fun j hj => c.cap j (mem_filter.mp hj).1,?_,?_⟩
  · intro j hj
    exact (Z j).pos.trans_le (g.funded_single price _
      (sub (mem_filter.mp hj).1) (c.low_id hj) (c.pair_facts hj).1.2.1)
  · intro j hj hw
    exact (c.active_pair h hr hg hj).2.2.2.2.2.2 hw
  · intro i _
    apply g.funded_assign price
    · intro j hj
      exact sub (mem_filter.mp (mem_filter.mp hj).1).1
    · intro j hj
      obtain ⟨hl,he⟩ := mem_filter.mp hj
      exact ⟨_,he ▸ c.low_id hl,(c.pair_facts hl).1.2.1⟩

theorem links :
    rows (pairSum s (g.lowRep F G s a b) (g.highRep F G s a b)) (livePairs T a b G s)
      ≤ rows (fun i => g.sig (Z i).cut) T ⊔ rows s G := by
  apply rows_le.mpr
  intro j hj
  obtain ⟨hl,hh⟩ := c.pair_facts hj
  let U := rows s G
  have hx : s (g.lowRep F G s a b j) - s (g.low F G s a b j) ∈ U :=
    (Submodule.Quotient.eq U).mp (repr_spec (shortRow s G) hl.1).2
  have hy : s (g.highRep F G s a b j) - s (g.high F G s a b j) ∈ U :=
    (Submodule.Quotient.eq U).mp (repr_spec (shortRow s G) hh.1).2
  have eq : s (g.low F G s a b j) + s (g.high F G s a b j) = g.sig (Z j).cut := by
    rcases g.order_choices F G s a b j with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
    · exact c.letter _ (mem_filter.mp hj).1
    · rw [add_comm]
      exact c.letter _ (mem_filter.mp hj).1
  apply Submodule.mem_sup.mpr
  refine ⟨_,row_mem _ (mem_filter.mp hj).1,_,U.add_mem hx hy,?_⟩
  change g.sig (Z j).cut + _ = _
  rw [← eq]
  unfold pairSum
  abel

theorem vanished {i : R} (hi : i ∈ T) (hz : i ∉ livePairs T a b G s) :
    ∃ e ∈ zone F s (rows s G), g.jump (Z i).cut e ≠ 0 := by
  by_cases h0 : shortRow s G (a i) = 0
  · exact ⟨_,zone_in.mpr ⟨(c.left _ hi).1,zero_class.mp h0⟩,(c.left _ hi).2⟩
  · have h1 : shortRow s G (b i) = 0 := by
      by_contra hh
      exact hz (mem_filter.mpr ⟨hi,h0,hh⟩)
    exact ⟨_,zone_in.mpr ⟨(c.right _ hi).1,zero_class.mp h1⟩,(c.right _ hi).2⟩

end LateCross
end
end R67.Net

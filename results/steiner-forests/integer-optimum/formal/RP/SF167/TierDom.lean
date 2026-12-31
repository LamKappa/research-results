import RP.SF167.TierP4
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {lead : Finset V → Mask D}

variable [Fintype D] [DecidableEq R]
theorem all_tiers (lead : Finset V → Mask D) {d : Mask D → ℚ} (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A)
    (hd : g.protectedFee Z A d) :
    (∀ j, 0 ≤ g.rebate P F Z A (g.tripleFee P F s Z lead) d j ∧ g.rebate P F Z A (g.tripleFee P F s Z lead) d j ≤ g.exposure Z A j) ∧
    ∀ {ι : Type} [Fintype ι] (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
      (∀ i, g.realizes P Q (masks i)) →
      faithful (evalRows masks) (rows id L) →
      ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
        g.bill H + (∑ j ∈ L, g.rebate P F Z A (g.tripleFee P F s Z lead) d j) ≤ g.bill F := by
  rcases A.eq_empty_or_nonempty with he|ha
  · subst A
    have hz (i : Mask D) : 0 ≤ d i := by
      rcases hd i with h|h
      · simpa [exposure,fiber] using h
      exact h.1
    have h0 (i : Mask D) : g.rebate P F Z ∅ (g.tripleFee P F s Z lead) d i=0 := by
      simp [rebate,exposure,singles,doubles,pricedPairs,fiber,gross,hz]
    refine ⟨fun i => by simp [h0,exposure,fiber],?_⟩
    intro ι _ Q masks L hp ha
    refine ⟨F \ (P ∪ Q),Subset.refl _,g.lift_serves hf.serves ?_,?_⟩
    · intro e h
      by_cases he : e ∈ P ∪ Q
      · exact mem_union_left _ he
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left
        (fun h' => he (mem_union_left _ h')),he⟩)
    simpa only [h0,sum_const_zero,add_zero] using
      g.bill_mono (show F \ (P ∪ Q) ⊆ F from sdiff_subset)
  exact new_p4_core lead hf hr book hd ha

variable {τ : Finset V → ℚ}

omit [DecidableEq R] [Fintype D] in
theorem share_old (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (hh : g.fixedTail P F Z A τ lead)
    (hw : g.admitted P F Z A τ m) (i : R) (hi : i ∈ g.doubles P F Z A) :
    m i ≤ g.tripleFee P F s Z lead i := by
  obtain ⟨ha,x,y,hxy⟩ := mem_filter.mp hi
  have hx (e : E) (he : e ∈ F)
      (ht : g.isolate P F (g.owner P F e) (g.sig (Z i).cut)=s e) :
      (if τ (g.owner P F e) ≤ (Z i).start then (1:ℚ) else 0) ≤ g.hitWord P F s lead e := by
    unfold hitWord
    split
    · next hp =>
      have h0 := hh _ ha (g.owner P F e) hp
      rw [word,ht] at h0
      rw [ite_eq_left (h0 (g.min_used hf hr he))]
    split <;> norm_num
  have h1 := hx x hxy.left.1 (hxy.recover hf hr (book.old i ha))
  have h2 := hx y hxy.right.1 (by
    rw [← hxy.word_split hr (book.old _ ha),map_add,g.isolate_row hf hr hxy.left.1,
      g.isolate_row hf hr hxy.right.1,ite_eq_right hxy.distinct,ite_eq_left rfl,zero_add])
  rw [amount_for hxy,allowedShare]
  apply ((hw _ ha).2 _ _ hxy).trans
  apply (add_le_add h1 h2).trans
  unfold hitWord
  split_ifs <;> norm_num [Tier.rate]

omit [DecidableEq R] in
theorem dominates (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (hh : g.fixedTail P F Z A τ lead)
    (hw : g.admitted P F Z A τ m) (d : Mask D → ℚ) (j : Mask D) :
    g.rebate P F Z A m d j ≤ g.rebate P F Z A (g.tripleFee P F s Z lead) d j := by
  unfold rebate
  apply add_le_add_right
  apply max_le_max _ le_rfl
  unfold gross
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [all_crossings]
  refine le_trans (sum_le_sum (s:=fiber (g.pricedPairs P F Z A m) (g.word Z) j)
    (fun i hi => mul_le_mul_of_nonneg_right
      (share_old hf hr book hh hw i (mem_filter.mp (mem_filter.mp hi).1).1)
      (show 0 ≤ duration Z i from (Z i).pos.le))) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset ..))
    fun i _ _ => mul_nonneg (triple_range _).1.le (Z i).pos.le

end
end R67.Net

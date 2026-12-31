import RP.SF167.TierDom
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {lead : Finset V → Mask D}


def raised (m : R → ℚ) (i : R) := (2/3)*(1+m i)
theorem raised_pos (m : R → ℚ) (i : R) (h : 0 ≤ m i) : 0 < raised m i := by
  unfold raised;linarith only [h]

variable [Fintype D] [DecidableEq R] {τ : Finset V → ℚ}

omit [DecidableEq R] [Fintype D] in
theorem bound_uplift (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (hh : g.fixedTail P F Z A τ lead)
    (hw : g.admitted P F Z A τ m) (i : R) (hi : i ∈ g.doubles P F Z A) :
    raised m i ≤ g.tripleFee P F s Z lead i := by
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
  have hu := ((hw _ ha).2 _ _ hxy).trans (add_le_add h1 h2)
  unfold hitWord at hu ⊢
  unfold raised
  split_ifs at hu ⊢ <;> norm_num [Tier.rate] <;> linarith only [hu]

omit [DecidableEq R] in
theorem better_table (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (hh : g.fixedTail P F Z A τ lead)
    (hw : g.admitted P F Z A τ m) (d : Mask D → ℚ) (j : Mask D) :
    g.rebate P F Z A (raised m) d j ≤ g.rebate P F Z A (g.tripleFee P F s Z lead) d j := by
  unfold rebate
  apply add_le_add_right
  apply max_le_max _ le_rfl
  unfold gross
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [all_crossings]
  refine le_trans (sum_le_sum (s:=fiber (g.pricedPairs P F Z A (raised m)) (g.word Z) j)
    (fun i hi => mul_le_mul_of_nonneg_right
      (bound_uplift hf hr book hh hw i (mem_filter.mp (mem_filter.mp hi).1).1)
      (show 0 ≤ duration Z i from (Z i).pos.le))) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset ..))
    fun i _ _ => mul_nonneg (triple_range _).1.le (Z i).pos.le


theorem refunds_full {d : Mask D → ℚ} (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (hh : g.fixedTail P F Z A τ lead)
    (hw : g.admitted P F Z A τ m) (hd : g.protectedFee Z A d) :
    (∀ j, 0 ≤ g.rebate P F Z A (raised m) d j ∧
      g.rebate P F Z A (raised m) d j ≤ g.exposure Z A j) ∧
    ∀ {ι : Type} [Fintype ι] (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
      (∀ i, g.realizes P Q (masks i)) →
      faithful (evalRows masks) (rows id L) →
      ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
        g.bill H + (∑ j ∈ L, g.rebate P F Z A (raised m) d j) ≤ g.bill F := by
  have h1 := all_tiers lead hf hr book hd
  have h2 := better_table hf hr book hh hw d
  constructor
  · intro j
    refine ⟨?_,(h2 _).trans (h1.1 j).2⟩
    apply add_nonneg (sum_nonneg fun _ _ => (Stamp.pos _).le)
    apply le_trans _ (le_max_left _ _)
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun i hi =>
      mul_nonneg (mem_filter.mp (mem_filter.mp hi).1).2.le (Z i).pos.le
  intro ι hi Q masks L hp ha
  obtain ⟨H,hH,hg,hb⟩ := h1.2 Q masks L hp ha
  exact ⟨H,hH,hg,(add_le_add_right (sum_le_sum (fun _ _ => h2 _)) _).trans hb⟩

end
end R67.Net

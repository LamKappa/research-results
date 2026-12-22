import RP.SF167.Lifetime
import RP.SF167.Raise
/-! A canonical post date for every true component. Each eligible earlier
date can only increase the simultaneous refund. Time and true row data in
this file are for the analysis, never the program's input. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
  (g : Net V E D) (P F : Finset E) (h : History E)

def dates : Finset ℚ :=
  insert (h.endTime+1)
    (((g.records h P 0).map (fun z => z.start + z.len)).toFinset)

def eligibleDates (c : Finset V) :=
  (g.dates P h).filter (fun t => g.twin P F (h.before P 0 t) c)

def earliest (c : Finset V) :=
  if h0 : (g.eligibleDates P F h c).Nonempty then
    (g.eligibleDates P F h c).min' h0 else h.endTime+1

theorem selected_date {w : E → ℚ} (hh : g.Progress P w h) (c : Finset V) :
    g.earliest P F h c ∈ g.eligibleDates P F h c := by
  have he : g.serves (h.before P 0 (h.endTime+1)) := by
    rw [growth_after hh _ _ (by linarith)]
    exact growth_end hh
  have ha : (g.eligibleDates P F h c).Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_insert_self _ _,twin_finished he P F c⟩⟩
  rw [earliest,dite_eq_left ha]
  exact min'_mem _ ha

theorem earliest_le {t : ℚ} (c : Finset V) (ht : t ∈ g.dates P h)
    (hh : g.twin P F (h.before P 0 t) c) :
    g.earliest P F h c ≤ t := by
  have hm : t ∈ g.eligibleDates P F h c := mem_filter.mpr ⟨ht,hh⟩
  have hn : (g.eligibleDates P F h c).Nonempty := ⟨t,hm⟩
  rw [earliest,dite_eq_left hn]
  exact min'_le _ _ hm

def recordMass (z : Stamp V) : ℚ :=
  if ht : ∃ a b, g.Two P F z.cut a b then
    g.tally P F ht.choose ht.choose_spec.choose z.start (g.earliest P F h)
  else 0

theorem recordMass_eq {a b : E} {z : Stamp V} (hn : g.Two P F z.cut a b) :
    g.recordMass P F h z = g.tally P F a b z.start (g.earliest P F h) := by
  have ht : ∃ a b, g.Two P F z.cut a b := ⟨a,b,hn⟩
  rw [recordMass,dite_eq_left ht]
  let i := ht.choose
  let j := ht.choose_spec.choose
  have hc : g.Two P F z.cut i j := ht.choose_spec.choose_spec
  have h1 : i=a ∨ i=b := by
    by_contra! he
    exact hc.left.2 (hn.unique _ hc.left.1 he.1 he.2)
  have h2 : j=a ∨ j=b := by
    by_contra! he
    exact hc.right.2 (hn.unique _ hc.right.1 he.1 he.2)
  have hne : i ≠ j := fun he => hc.distinct (congrArg _ he)
  change g.tally P F i j _ _ = _
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact False.elim (hne (h1.trans h2.symm))
  · rw [h1,h2]
  · rw [h1,h2,tally,tally,add_comm]
  · exact False.elim (hne (h1.trans h2.symm))

theorem mass_ok {R : Type} (Z : R → Stamp V) (A : Finset R) :
    g.admitted P F Z A (g.earliest P F h) (g.recordMass P F h ∘ Z) := by
  intro i _
  simp only [Function.comp_apply]
  constructor
  · unfold recordMass
    split
    · unfold tally; split_ifs <;> norm_num
    · exact le_rfl
  · intro a b he
    exact (g.recordMass_eq P F h he).le

variable [Fintype D]

def credit (j : Mask D) : ℚ :=
  let arr := g.records h P 0
  g.rebate P F arr.get univ (raised (g.recordMass P F h ∘ arr.get)) (g.fee arr.get univ) j

theorem no_records (he : g.records h P 0 = []) (j : Mask D) :
    g.credit P F h j = 0 := by
  have hi : IsEmpty (Fin (g.records h P 0).length) := by
    rw [he]; exact Fin.isEmpty
  have hd := (g.fee_spec (g.records h P 0).get univ).2 j
  have hc : g.exposure (g.records h P 0).get univ j = 0 := by
    simp [exposure,fiber]
  have hd' := le_antisymm (hd.2.trans_eq hc) hd.1
  unfold credit
  dsimp only
  unfold rebate
  rw [hd']
  unfold gross exposure
  simp [fiber,singles,doubles,pricedPairs]


/-- All actions use the very same table derived from the ordinary history.
Empty records are handled even when there are no edges or demands. -/
theorem refunds (hf : g.Minimal P F) (hh : g.Progress P g.cost h) :
    (∀ j, 0 ≤ g.credit P F h j ∧
      g.credit P F h j ≤ g.exposure (g.records h P 0).get univ j) ∧
    ∀ {ι : Type} [Fintype ι] (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
      (∀ i, g.realizes P Q (masks i)) →
      faithful (evalRows masks) (rows id L) →
      ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
        g.bill H + (∑ j ∈ L, g.credit P F h j) ≤ g.bill F := by
  by_cases he : g.records h P 0 = []
  · constructor
    · intro j
      rw [g.no_records P F h he]
      exact ⟨le_rfl,sum_nonneg (fun i _ => (Stamp.pos _).le)⟩
    · intro ι _ Q masks L _ _
      have h0 := g.completes_trim (g.completes_monotone hf.serves Q)
      exact ⟨_,sdiff_subset_sdiff (Subset.refl _) (Subset.refl _),h0,
        by simp only [g.no_records P F h he,sum_const_zero,add_zero]; exact g.bill_mono sdiff_subset⟩
  let arr := g.records h P 0
  let Z := arr.get
  have hbook : g.Funded P Z univ := by
    have hr (i : Fin arr.length) := g.record_active hh 0 _ (arr.get_mem i)
    refine ⟨fun i _ => (hr i).1,fun i _ => (hr i).2.1,?_⟩
    intro e
    rw [sum_get arr (fun z => g.charge z e)]
    exact g.record_cost hh g.nn 0 e
  obtain ⟨s,hr⟩ := g.routes_of_completion hf.serves
  have ht := fixed_from_twins hh F (g.earliest P F h)
    (fun c => (mem_filter.mp (g.selected_date P F h hh c)).2)
  exact refunds_full hf hr hbook ht (g.mass_ok P F h _ _) (g.fee_spec _ _).1

variable [Fintype E]
omit [Fintype V] [DecidableEq V] [Fintype D] in
theorem optimal_minimal (hg : g.possible) (P : Finset E) :
    ∃ F, g.Minimal P F ∧ g.bill F = g.opt P := by
  obtain ⟨A,hm,_,he⟩ := g.opt_cert hg P
  obtain ⟨H,hsub,hf⟩ := g.residual_minimal hm.1
  exact ⟨H,hf,le_antisymm ((g.bill_mono hsub).trans_eq he) (g.opt_le hf.serves)⟩

theorem refunded_opt (hg : g.possible) (es : List E) (hall : ∀ i, i ∈ es) (P : Finset E) :
    ∃ W : Mask D → ℚ,
      (∀ j, 0 ≤ W j ∧ W j ≤ g.exposure (g.records (g.ordinary es P) P 0).get univ j) ∧
      ∀ {ι : Type} [Fintype ι] (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
        (∀ i, g.realizes P Q (masks i)) →
        faithful (evalRows masks) (rows id L) →
        g.opt (P ∪ Q) + (∑ j ∈ L, W j) ≤ g.opt P := by
  obtain ⟨F,hf,heq⟩ := g.optimal_minimal hg P
  obtain ⟨hw,hq⟩ := g.refunds P F _ hf (g.ordinary_spec hg es hall P)
  refine ⟨_,hw,?_⟩
  intro ι _ Q masks L hp hi
  obtain ⟨H,_,hc,hv⟩ := hq Q masks L hp hi
  exact (add_le_add_left (g.opt_le hc) _).trans (hv.trans_eq heq)
end
end R67.Net

import RP.SF18.WidePublic
import RP.SF18.Prices
namespace RSF.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {part : R → Finset E} {m : R → ℚ}
    {lead : Finset V → Mask D}

def cutEdges (g : Net V E D) (F : Finset E) (Z : R → Stamp V) (j : R) :=
  F.filter fun e => g.jump (Z j).cut e ≠ 0

def multiEvents [DecidableEq V] (g : Net V E D) (P F : Finset E) (Z : R → Stamp V) (A : Finset R) :=
  A.filter fun j => 2 ≤ (g.cutEdges F Z j).card ∧
     Set.InjOn (g.owner P F) (g.cutEdges F Z j)

def worldFee (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (Z : R → Stamp V) (lead : Finset V → Mask D) (i : R) :=
  4*Wide.rate (g.chosenMark P F s lead) (g.cutEdges F Z) i

omit [DecidableEq E] [Fintype V] in
theorem sum_crossed (hr : g.Routing P F s) {i : R} (h : g.closed P (Z i).cut) :
    Wide.whole s (g.cutEdges F Z) i = g.sig (Z i).cut := by
  rw [←g.routed_sum hr h]
  unfold Wide.whole cutEdges
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  rcases bit_cases (g.jump (Z i).cut e) with h0|h1
  · simp [h0]
  · simp [h1]

theorem never_both [DecidableEq V] (g : Net V E D) :
    Disjoint (g.singles F Z A) (g.multiEvents P F Z A) := by
  apply disjoint_left.mpr
  intro j hu ht
  obtain ⟨e,_,_,hs⟩ := (mem_filter.mp hu).2
  have he : g.cutEdges F Z j ⊆ {e} := by
    intro i hi
    obtain ⟨h',hn⟩ := mem_filter.mp hi
    exact mem_singleton.mpr (by by_contra hh; exact hn (hs _ h' hh))
  have h₁ := (mem_filter.mp ht).2.1
  have h₂ := card_le_card he
  rw [card_singleton] at h₂
  omega

variable [Fintype D]

def worldRebate [DecidableEq V] (g : Net V E D) (P F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (m : R → ℚ) (d : Mask D → ℚ) (j : Mask D) :=
  g.exposure Z (g.singles F Z A) j +
    max (gross (g.multiEvents P F Z A) (g.word Z) (duration Z) m j)
      (g.exposure Z (g.doubles P F Z A) j - d j)

theorem general_data [DecidableEq V] (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (lead : Finset V → Mask D) :
    let m := g.worldFee P F s Z lead
    ∃ l r, g.GeneralRows P F s Z A (g.singles F Z A) (g.multiEvents P F Z A)
      (g.cutEdges F Z) m lead (g.twoAt P F Z A) l r := by
  intro m
  have hp : g.Many P F s Z (g.multiEvents P F Z A) (g.cutEdges F Z) m lead := by
    refine ⟨fun _ _ _ h => mem_filter.mp h,?_,fun _ h => (mem_filter.mp h).2.2,
      fun _ _ => le_rfl, fun _ h => sum_crossed hr (book.old _ (mem_filter.mp h).1)⟩
    exact fun j hj => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
      (mem_filter.mp hj).2.1)
  obtain ⟨l,r,hs,ht⟩ := sides_exist hf hr book
  refine ⟨l,r,book,filter_subset _ _,filter_subset _ _,g.never_both,
    fun _ hi => first_crossing book hr hi,hp,?_,fun _ => twoAt_sub,
    fun _ hj _ hi => not_single hf hr book hj hi,hs,ht⟩
  exact fun _ _ => mul_nonneg (by norm_num) (Wide.rate_good ..).1.le

variable [DecidableEq V]
variable [DecidableEq R]
theorem many_refund (lead : Finset V → Mask D) {d : Mask D → ℚ} (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A)
    (hd : g.protectedFee Z A d)
    (ha : A.Nonempty) :
    (∀ j, 0 ≤ g.worldRebate P F Z A (g.worldFee P F s Z lead) d j ∧ g.worldRebate P F Z A (g.worldFee P F s Z lead) d j ≤ g.exposure Z A j) ∧
    ∀ {ι : Type} [Fintype ι] (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
      (∀ i, g.realizes P Q (masks i)) →
      faithful (evalRows masks) (rows id L) →
      ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
        g.bill H + (∑ j ∈ L, g.worldRebate P F Z A (g.worldFee P F s Z lead) d j) ≤ g.bill F := by
  have ne : Nonempty E := by
    obtain ⟨i,hi⟩ := ha
    have hc : ¬g.closed F (Z i).cut := fun h => book.active _ hi
      (g.serves_iff.mp hf.serves _ (g.closed_union.mpr ⟨book.old _ hi,h⟩))
    obtain ⟨e,_,_⟩ := g.witness_cross hc
    exact ⟨e⟩
  have hn : Nonempty D := by
    obtain ⟨i,hi⟩ := ha
    by_contra hn'
    exact book.active i hi (funext fun x => (hn' ⟨x⟩).elim)
  obtain ⟨l,r,h⟩ := general_data hf hr book lead
  let m := g.worldFee P F s Z lead
  let T := g.multiEvents P F Z A
  let K := g.twoAt P F Z A
  let w := g.word Z
  let y := duration Z
  let U := g.singles F Z A
  have hg (j : Mask D) : 0 ≤ gross T w y m j :=
    div_nonneg (sum_nonneg (fun i hi =>
      mul_nonneg (h.nm _ (mem_filter.mp hi).1) (Z i).pos.le)) (by norm_num)
  have cap (j : Mask D) : (∑ i ∈ K j, y i) ≤ g.exposure Z A j :=
    sum_le_sum_of_subset_of_nonneg (h.hit j) (fun i _ _ => (Z i).pos.le)
  have hle (key : Mask D → D)
      (hk : ∀ j : Mask D, j ≠ 0 → j (key j) ≠ 0) (j : Mask D) :
      g.worldRebate P F Z A (g.worldFee P F s Z lead) d j ≤ letterPay A U T w y m key K j := by
    apply add_le_add_right
    apply max_le (le_max_left _ _)
    by_cases h0 : j=0
    · have hK : K j = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        exact h.present ⟨_,hi⟩ h0
      have hd0 : 0 ≤ d j := by
        rcases hd j with h1|h1
        · exact (show 0 ≤ g.exposure Z A j from sum_nonneg fun i _ => (Z i).pos.le).trans h1
        · exact h1.1
      apply le_trans _ ((hg j).trans (le_max_left _ _))
      change (∑ i ∈ K j, y i) - d j ≤ 0
      rw [hK,sum_empty]
      linarith
    rcases hd j with h1|h1
    · exact (sub_nonpos.mpr ((cap j).trans h1)).trans ((hg j).trans (le_max_left _ _))
    · apply le_trans _ (le_max_right _ _)
      apply sub_le_sub_left
      have h2 := h1.2 (key j) (hk j h0)
      have h3 := fiber_off A w y key (hk j h0)
      change offKey A w y key j + g.exposure Z A j = timeOn A w y (key j) at h3
      linarith only [h2,h3]
  constructor
  · obtain ⟨key,hk⟩ := best_key A w y
    intro j
    exact ⟨add_nonneg (sum_nonneg (fun i _ => (Z i).pos.le))
      ((hg j).trans (le_max_left _ _)),
      (hle key (fun x hx => (hk x hx).1) j).trans (h.range_pay key j).2⟩
  intro ι hι Q masks L phys auth
  obtain ⟨key,hk,pay⟩ := h.all_actions (ι:=ι) hf hr
  obtain ⟨H,hsub,hc,hp⟩ := pay Q masks L phys auth
  have sum := sum_le_sum (s:=L) fun j _ => hle key (fun x hx => (hk x hx).1) j
  exact ⟨H,hsub,hc,(add_le_add_right sum _).trans hp⟩

end
end RSF.Net




import RP.SF167.FullDelete
import RP.SF167.RealWide
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {part : R → Finset E} {m : R → ℚ}
    {lead : Finset V → Mask D}

variable [DecidableEq V] [Fintype D] {hist : History E}

def extraRate (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (Z : R → Stamp V) (lead : Finset V → Mask D)
    (f : Mask D → Finset (Mask D)) :=
  fullRate s (g.word Z) (g.cutEdges F Z) (g.worldFee P F s Z lead) f

variable [DecidableEq R]
theorem extra_refund (lead : Finset V → Mask D) {d : Mask D → ℚ} (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A)
    (hd : g.protectedFee Z A d)
    (ha : A.Nonempty) {f : Mask D → Finset (Mask D)} (hf' : g.Extension P hist f)
    (shown : ∀ i ∈ A,g.word Z i ∈ g.labels P hist) :
    (∀ j, 0 ≤ g.worldRebate P F Z A (g.extraRate P F s Z lead f) d j ∧ g.worldRebate P F Z A (g.extraRate P F s Z lead f) d j ≤ g.exposure Z A j) ∧
    ∀ {ι : Type} [Fintype ι] (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
      (∀ i, g.realizes P Q (masks i)) →
      faithful (evalRows masks) (rows id (L.biUnion f)) →
      ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
        g.bill H + (∑ j ∈ L, g.worldRebate P F Z A (g.extraRate P F s Z lead f) d j) ≤ g.bill F := by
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
  let m := g.extraRate P F s Z lead f
  let T := g.multiEvents P F Z A
  let K := g.twoAt P F Z A
  let w := g.word Z
  let y := duration Z
  let U := g.singles F Z A
  have hg (j : Mask D) : 0 ≤ gross T w y m j :=
    div_nonneg (sum_nonneg (fun i hi =>
      mul_nonneg ((h.fullRate_bound f _ (mem_filter.mp hi).1).1) (Z i).pos.le)) (by norm_num)
  have cap (j : Mask D) : (∑ i ∈ K j, y i) ≤ g.exposure Z A j :=
    sum_le_sum_of_subset_of_nonneg (h.hit j) (fun i _ _ => (Z i).pos.le)
  have hle (key : Mask D → D)
      (hk : ∀ j : Mask D, j ≠ 0 → j (key j) ≠ 0) (j : Mask D) :
      g.worldRebate P F Z A (g.extraRate P F s Z lead f) d j ≤ letterPay A U T w y m key K j := by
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
      (hle key (fun x hx => (hk x hx).1) j).trans (h.fullRate_range f key j).2⟩
  intro ι hι Q masks L phys auth
  obtain ⟨key,hk,pay⟩ := h.expanded_actions (ι:=ι) hf hr hf' shown
  obtain ⟨H,hsub,hc,hp⟩ := pay Q masks L phys auth
  have sum := sum_le_sum (s:=L) fun j _ => hle key (fun x hx => (hk x hx).1) j
  exact ⟨H,hsub,hc,(add_le_add_right sum _).trans hp⟩

end
end R67.Net

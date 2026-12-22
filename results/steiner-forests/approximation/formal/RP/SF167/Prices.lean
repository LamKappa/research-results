import RP.SF167.TwoCrossings
/-! Derive the actual shared refund table. Rates count all two-owner
crossings with a sufficiently late endpoint. Lower rates can be requested. -/
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A : Finset R} {τ : Finset V → ℚ} {lead : Finset V → Mask D}

def fixedTail (g : Net V E D) (P F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (τ : Finset V → ℚ) (lead : Finset V → Mask D) : Prop :=
  ∀ i ∈ A, ∀ c, τ c ≤ (Z i).start →
    g.isolate P F c (g.word Z i) ≠ 0 → g.isolate P F c (g.word Z i) = lead c

def tally (g : Net V E D) (P F : Finset E) (a b : E) (t : ℚ) (τ : Finset V → ℚ) : ℚ :=
  (if τ (g.owner P F a) ≤ t then 1 else 0) + if τ (g.owner P F b) ≤ t then 1 else 0

def admitted (g : Net V E D) (P F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (τ : Finset V → ℚ) (m : R → ℚ) : Prop :=
  ∀ i ∈ A, 0 ≤ m i ∧ ∀ a b, g.Two P F (Z i).cut a b →
    m i ≤ g.tally P F a b (Z i).start τ

def pricedPairs (g : Net V E D) (P F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (m : R → ℚ) := (g.doubles P F Z A).filter (fun i => 0 < m i)

omit [DecidableEq V] in
theorem priced_sub {m : R → ℚ} : g.pricedPairs P F Z A m ⊆ A :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem late_from_data [Nonempty E] {m : R → ℚ}
    (hf : g.Minimal P F) (hr : g.Routing P F s) (book : g.Funded P Z A)
    (hh : g.fixedTail P F Z A τ lead) (hw : g.admitted P F Z A τ m) :
    ∃ a b, g.LateCross P F s Z (g.pricedPairs P F Z A m) a b m τ lead := by
  let T := g.pricedPairs P F Z A m
  have ex : ∀ j : R, ∃ a b, j ∈ T → g.Two P F (Z j).cut a b := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨a,b,h⟩ := (mem_filter.mp (mem_filter.mp hj).1).2
      exact ⟨a,b,fun _ => h⟩
    · exact ⟨Classical.arbitrary _,Classical.arbitrary _,fun h => (hj h).elim⟩
  choose a b ha using ex
  have bound (j) (hj : j ∈ T) := (hw j (priced_sub hj)).2 _ _ (ha _ hj)
  refine ⟨a,b,fun _ hj => (ha _ hj).left,fun _ hj => (ha _ hj).right,
    fun _ hj => (ha _ hj).distinct,?_,?_,?_,?_,?_⟩
  · intro j hj i hi ht
    have hx := ha _ hj
    have hp := book.old j (priced_sub hj)
    have hl := hh _ (priced_sub hj) (g.owner P F i) ht
    rcases hi with rfl | rfl
    · have heq := hx.recover hf hr hp
      unfold word at hl
      rw [heq] at hl
      exact hl (g.min_used hf hr hx.left.1)
    · have heq : g.isolate P F (g.owner P F (b j)) (g.sig (Z j).cut) = s (b j) := by
        rw [← hx.word_split hr hp,map_add,g.isolate_row hf hr hx.left.1,
          g.isolate_row hf hr hx.right.1,ite_eq_right hx.distinct,ite_eq_left rfl,zero_add]
      unfold word at hl
      rw [heq] at hl
      exact hl (g.min_used hf hr hx.right.1)
  · intro j hj
    have h1 := bound j hj
    have hp := (mem_filter.mp hj).2
    unfold tally at h1
    by_contra! h
    rw [ite_eq_right h.1.not_ge,ite_eq_right h.2.not_ge] at h1
    linarith
  · intro j hj hm
    have h1 := bound j hj
    unfold tally at h1
    split_ifs at h1 <;> first | constructor <;> assumption | linarith
  · intro j hj
    have h1 := bound j hj
    unfold tally at h1
    split_ifs at h1 <;> linarith
  · intro j hj
    exact (ha _ hj).word_split hr (book.old _ (priced_sub hj))

variable [Fintype D] [Nonempty E] {m : R → ℚ}

theorem actual_ledger (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (hh : g.fixedTail P F Z A τ lead)
    (hw : g.admitted P F Z A τ m) :
    ∃ a b l r, g.LedgerRows P F s Z A (g.singles F Z A) (g.pricedPairs P F Z A m)
      a b m τ lead (g.twoAt P F Z A) l r := by
  obtain ⟨a,b,hab⟩ := late_from_data hf hr book hh hw
  obtain ⟨l,r,hs,ht⟩ := sides_exist hf hr book
  exact ⟨a,b,l,r,book,filter_subset _ _,priced_sub,
    Disjoint.mono_right (filter_subset _ _) (g.disjoint_crossing _ _ _ _),
    fun _ hi => first_crossing book hr hi,hab,
    fun _ hi => (mem_filter.mp hi).2.le,fun _ => twoAt_sub,
    fun _ hj _ hi => not_single hf hr book hj hi,hs,ht⟩


def exposure (g : Net V E D) (Z : R → Stamp V) (A : Finset R) (j : Mask D) :=
  ∑ i ∈ fiber A (g.word Z) j, (Z i).len

def rebate (g : Net V E D) (P F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (m : R → ℚ) (d : Mask D → ℚ) (j : Mask D) :=
  g.exposure Z (g.singles F Z A) j +
    max (gross (g.pricedPairs P F Z A m) (g.word Z) (duration Z) m j)
      (g.exposure Z (g.doubles P F Z A) j - d j)

/-- d is the total exposure of a competing name outside j, or a cap
large enough to suppress the second refund. -/
def protectedFee (g : Net V E D) (Z : R → Stamp V) (A : Finset R)
    (d : Mask D → ℚ) : Prop :=
  ∀ j, (g.exposure Z A j ≤ d j) ∨ (0 ≤ d j ∧
    ∀ x, j x ≠ 0 → timeOn A (g.word Z) (duration Z) x ≤ d j + g.exposure Z A j)

variable [DecidableEq R]

/-- The remaining material for an arbitrary authenticated action is chosen
only after all simultaneous claims have been made. -/
theorem p4 {d : Mask D → ℚ} (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (hh : g.fixedTail P F Z A τ lead)
    (hw : g.admitted P F Z A τ m) (hd : g.protectedFee Z A d)
    (ha : A.Nonempty) :
    (∀ j, 0 ≤ g.rebate P F Z A m d j ∧ g.rebate P F Z A m d j ≤ g.exposure Z A j) ∧
    ∀ {ι : Type} [Fintype ι] (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
      (∀ i, g.realizes P Q (masks i)) →
      faithful (evalRows masks) (rows id L) →
      ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
        g.bill H + (∑ j ∈ L, g.rebate P F Z A m d j) ≤ g.bill F := by
  have hn : Nonempty D := by
    obtain ⟨i,hi⟩ := ha
    by_contra hn'
    exact book.active i hi (funext fun x => (hn' ⟨x⟩).elim)
  obtain ⟨a,b,l,r,h⟩ := actual_ledger hf hr book hh hw
  let T := g.pricedPairs P F Z A m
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
      g.rebate P F Z A m d j ≤ letterPay A U T w y m key K j := by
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
end R67.Net

import RP.SF165.Ledger.Four

/-! Only eight additional names beyond the two anchors, also for a target
which is not the label of an edge. -/
namespace R65.Test
open R67 R67.Guard Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {u l : E × E} {e j : E} {a b d : D} {x y : Mask D} {J : Finset V}
    {R S : Finset D}
    (hm : g.Minimal P F) (hr : g.Routing P F v)

variable [DecidableEq D]
def Exact (F : Finset E) (v : E → Mask D) (R : Finset D) (x y : Mask D) :=
  ∀ e ∈ F, ∀ f ∈ F, v e + v f = x + y →
    agrees R (v e) x → agrees R (v f) y → v e = x ∧ v f = y

omit [DecidableEq D] [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem flip (h : Exact F v R x y) : Exact F v R y x := by
  intro e he f hf hg hu hv
  exact (h f hf e he ((add_comm ..).trans (hg.trans (add_comm ..))) hv hu).symm

omit [DecidableEq D] [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem enlarge (h : Exact F v R x y) (hs : R ⊆ S) : Exact F v S x y :=
  fun _ he _ hf hg hu hv => h _ he _ hf hg (restrict hu hs) (restrict hv hs)

include hm hr in
theorem eight_raw (he : g.target P F a = g.target P F b)
    (ha : a ∈ R) (hb : b ∈ R) (hx : x a ≠ 0) (hy : y a = 0) (hz : y b ≠ 0) :
    ∃ S : Finset D, S.card ≤ 8 ∧ Exact F v (R ∪ S) x y := by
  obtain ⟨A,hA,h₁⟩ := two hm hr a x
  obtain ⟨B,hB,h₂⟩ := two hm hr b y
  obtain ⟨C,hC,h₃⟩ := four hm hr he x y
  refine ⟨(A ∪ B) ∪ C,(card_union_le ..).trans
    (by have := card_union_le A B;omega),?_⟩
  intro e hv f hw hsum hu hz'
  have h₀ : v e a ≠ 0 := by rw [hu _ (mem_union_left _ ha)];exact hx
  have h₀' : v f b ≠ 0 := by rw [hz' _ (mem_union_left _ hb)];exact hz
  have ht : Match F v a b x y (e,f) :=
    ⟨hv,hw,h₀,(hz' _ (mem_union_left _ ha)).trans hy,h₀',hsum⟩
  apply never_extra ht
  · exact h₁ e (mem_filter.mpr ⟨hv,h₀⟩)
      (restrict hu (subset_union_left.trans (subset_union_left.trans subset_union_right)))
  · exact h₂ f (mem_filter.mpr ⟨hw,h₀'⟩)
      (restrict hz' (subset_union_right.trans (subset_union_left.trans subset_union_right)))
  · exact h₃ _ ht (restrict hu (subset_union_right.trans subset_union_right))

def Local (g : Net V E D) (P F : Finset E) (J : Finset V) (x : Mask D) :=
  ∀ d,x d ≠ 0 → g.target P F d = J

include hm hr in
theorem localize (ha : a ∈ R) (hx : x a ≠ 0) (hl : Local g P F J x)
    (he : e ∈ F) (hu : agrees (R ∪ S.filter (fun d => g.target P F d = J)) (v e) x) :
    agrees (R ∪ S) (v e) x := by
  intro d hd
  by_cases hb : g.target P F d = J
  · rcases mem_union.mp hd with h|h
    · exact hu d (mem_union_left _ h)
    · exact hu d (mem_union_right _ (mem_filter.mpr ⟨h,hb⟩))
  have hv : v e a ≠ 0 := by rw [hu _ (mem_union_left _ ha)];exact hx
  have hn : v e d = 0 := by
    by_contra hn
    exact hb ((g.owned hm hr he hn).trans ((g.owned hm hr he hv).symm.trans (hl _ hx)))
  exact hn.trans ((not_ne_iff.mp (mt (hl d) hb)).symm)

include hm hr in
theorem eight (ha : a ∈ R) (hb : b ∈ R) (hx : x a ≠ 0) (hy : y a = 0) (hz : y b ≠ 0)
    (hl : Local g P F J x) (hl' : Local g P F J y) :
    ∃ S : Finset D, S.card ≤ 8 ∧ (∀ d ∈ S,g.target P F d = J) ∧ Exact F v (R ∪ S) x y := by
  obtain ⟨S,hS,h₁⟩ := eight_raw hm hr ((hl _ hx).trans (hl' _ hz).symm) ha hb hx hy hz
  refine ⟨S.filter (fun d => g.target P F d = J),(card_filter_le _ _).trans hS,
    fun _ hd => (mem_filter.mp hd).2,?_⟩
  exact fun _ he _ hf hu ht hv => h₁ _ he _ hf hu
    (localize hm hr ha hx hl he ht) (localize hm hr hb hz hl' hf hv)

end
end R65.Test

import RP.SF167.Rent
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}


def score (F : Finset E) (p : V → ℚ) := g.bill F + g.rent F p
structure Stable (F : Finset E) (p : V → ℚ) : Prop where
  forest : g.forest F
  nn : ∀ v, 0 ≤ p v
  noLess : ∀ H ⊆ F, g.score F p ≤ g.score H p

theorem min_connection (hp : ∀ v, 0 ≤ p v)
    (h : ∀ x y, g.walk F x y → g.walk T x y) : g.rent T p ≤ g.rent F p := by
  obtain ⟨B,hb,he⟩ := g.rent_selected T hp
  rw [he]
  exact g.rent_caps p (fun x hx y hy h' => hb _ hx _ hy (h _ _ h'))

omit [DecidableEq V] [Fintype V] in
theorem bypass {i : E} (h : g.walk (F.erase i) (g.ends i).1 (g.ends i).2)
    (hw : g.walk F x y) : g.walk (F.erase i) x y := by
  apply g.walk_iff_cut.mpr
  intro l hl
  apply g.walk_const hw
  intro j hj
  rcases eq_or_ne j i with h'|h'
  · subst j; exact g.walk_const h hl
  exact hl _ (mem_erase.mpr ⟨h',hj⟩)

/-- Tie-breaking by number of physical edge IDs gives an acyclic minimizer. -/
theorem stabilize (hp : ∀ v, 0 ≤ p v) (C : Finset E) :
    ∃ F ⊆ C, g.Stable F p ∧ ∀ T ⊆ C, g.score F p ≤ g.score T p := by
  let ok := fun F => ∀ T ⊆ C, g.score F p ≤ g.score T p
  let K := C.powerset.filter ok
  have hk : K.Nonempty := by
    obtain ⟨F,hf,hmin⟩ := exists_min_image C.powerset (fun F => g.score F p)
      ⟨C,mem_powerset.mpr (Subset.refl _)⟩
    exact ⟨F,mem_filter.mpr ⟨hf,fun T ht => hmin T (mem_powerset.mpr ht)⟩⟩
  obtain ⟨F,hf,hmin⟩ := exists_min_image _ card hk
  obtain ⟨hf',ho⟩ := mem_filter.mp hf
  have hs := mem_powerset.mp hf'
  refine ⟨F,hs,⟨?_,hp,fun _ h => ho _ (h.trans hs)⟩,ho⟩
  intro i hi h
  have he := g.min_connection hp (T:=F.erase i) (F:=F) (fun _ _ => g.bypass h)
  have hb := g.bill_mono (erase_subset i F)
  have hh : g.score (F.erase i) p ≤ g.score F p := add_le_add hb he
  have h' := hmin (F.erase i) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),
    fun _ ht => hh.trans (ho _ ht)⟩)
  exact (card_lt_card (erase_ssubset hi)).not_ge h'

theorem local_rent (hu : U ∈ g.parts F) (hU : R ⊆ g.partEdges F F U)
    (hf : g.Stable F p) (ha : a ∈ U) (hb : g.independent (F \ R) B) :
    Split.Apart (g.face F a) R (B ∩ U) ∧
    (∑ v ∈ B, p v) + peak p U ≤ g.rent F p + ∑ v ∈ B ∩ U, p v := by
  have hr := hU.trans (g.owned_sub _ _ _)
  constructor
  · intro x hx y hy he
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    obtain ⟨h3,h4⟩ := mem_inter.mp hy
    exact hb _ h1 _ h3 (g.piece hf.forest (g.same_part hu h2 h4)
      (g.same_part hu h2 ha) hr (fun _ h _ => h) he)
  · have hother (W) (hw : W ∈ (g.parts F).erase U) :
        (∑ v ∈ B ∩ W, p v) ≤ peak p W := by
      obtain ⟨hne,hW⟩ := mem_erase.mp hw
      apply peak_one p inter_subset_right
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨h3,h4⟩ := mem_inter.mp hy
      apply hb _ h1 _ h3
      apply g.piece hf.forest (g.same_part hW h2 h4) (g.walk_self _ _) hr (R:=∅)
      · intro i hi hi'
        have eu := (mem_filter.mp (hU hi)).2
        exact False.elim (hne (((g.eq_of_in_part hW x).mp h2).trans
          ((g.block_eq.mpr hi').symm.trans eu)))
      · simp [Split.Same]
    have hle := sum_le_sum hother
    rw [sum_erase_eq_sub hu,sum_erase_eq_sub hu,g.sum_parts] at hle
    unfold rent
    linarith only [hle]

theorem deletion_bound (hu : U ∈ g.parts F) (hU : R ⊆ g.partEdges F F U)
    (hf : g.Stable F p) (ha : a ∈ U) :
    ∃ B ⊆ U, Split.Apart (g.face F a) R B ∧ g.bill R + peak p U ≤ ∑ v ∈ B, p v := by
  obtain ⟨B,hb,he⟩ := g.rent_selected (F \ R) hf.nn
  obtain ⟨h1,h2⟩ := g.local_rent hu hU hf ha hb
  have hs := hf.noLess (F \ R) sdiff_subset
  unfold score at hs
  refine ⟨_,inter_subset_right,h1,?_⟩
  linarith only [he,h2,hs,g.bill_diff (hU.trans (g.owned_sub _ _ _))]

end
end R67.Net

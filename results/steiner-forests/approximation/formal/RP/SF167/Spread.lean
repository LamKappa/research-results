import RP.SF167.Rent
/-! The rank is only a count of occupied old blocks. It is never used as
the criterion that the original named requirements have been met. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}


def spread (F : Finset E) (S : Finset V) := (S.image (g.block F)).card

theorem separated (F : Finset E) (S : Finset V) :
    ∃ B ⊆ S, g.independent F B ∧ B.card = g.spread F S := by
  have h : Set.SurjOn (g.block F) S ↑(S.image (g.block F)) := by
    intro U hu
    obtain ⟨v,hv,he⟩ := mem_image.mp hu
    exact ⟨v,hv,he⟩
  obtain ⟨B,hb,hinj,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ h
  refine ⟨B,hb,fun _ h1 _ h2 hw => hinj h1 h2 (g.block_eq.mpr hw),?_⟩
  unfold spread
  rw [← he,card_image_of_injOn hinj]

theorem independent_card (hi : g.independent F B) :
    (B.image (g.block F)).card = B.card :=
  card_image_of_injOn (fun _ hx _ hy he => hi _ hx _ hy (g.block_eq.mp he))

theorem separated_bound (hi : g.independent F B) (hb : B ⊆ S) :
    B.card ≤ g.spread F S := by
  rw [← g.independent_card hi]
  exact card_le_card (image_mono _ hb)

theorem spread_anti (h : ∀ x ∈ S, ∀ y ∈ S, g.walk F x y → g.walk T x y) :
    g.spread T S ≤ g.spread F S := by
  obtain ⟨B,hb,hi,he⟩ := g.separated T S
  rw [← he]
  exact g.separated_bound (fun _ hx _ hy hw => hi _ hx _ hy (h _ (hb hx) _ (hb hy) hw)) hb

theorem spread_eq (h : ∀ x ∈ S, ∀ y ∈ S, g.walk F x y ↔ g.walk T x y) :
    g.spread T S = g.spread F S :=
  le_antisymm (g.spread_anti (fun x hx y hy => (h x hx y hy).mp))
    (g.spread_anti (fun x hx y hy => (h x hx y hy).mpr))

theorem spread_strict (hf : F ⊆ T) (hx : x ∈ S) (hy : y ∈ S)
    (hne : ¬g.walk F x y) (hw : g.walk T x y) :
    g.spread T S < g.spread F S := by
  obtain ⟨B,hb,hi,he⟩ := g.separated T S
  have hi' : g.independent F B := fun _ hx _ hy h => hi _ hx _ hy (g.lift_walk h hf)
  rw [← he,← g.independent_card hi']
  apply card_lt_card
  refine ⟨image_mono _ hb,?_⟩
  intro ha
  obtain ⟨a,ha',he'⟩ := mem_image.mp (ha (mem_image_of_mem _ hx))
  obtain ⟨b,hb',he''⟩ := mem_image.mp (ha (mem_image_of_mem _ hy))
  have h1 := g.lift_walk (g.block_eq.mp he') hf
  have h2 := g.lift_walk (g.block_eq.mp he'') hf
  have h := hi _ ha' _ hb' (g.walk_trans h1 (g.walk_trans hw (g.walk_symm h2)))
  subst b
  exact hne (g.block_eq.mp (he'.symm.trans he''))

theorem unaffected (hw : g.walk (insert i F) x y) (hx : ¬g.walk F x (g.ends i).1)
    (hy : ¬g.walk F x (g.ends i).2) : g.walk F x y := by
  have hc : g.closed (insert i F) (tag (g.block F x)) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · simp [tag,in_block,mt (fun h => g.walk_symm h) hx,mt (fun h => g.walk_symm h) hy]
    · exact g.const_part (g.mem_parts _ _) _ h
  exact g.walk_symm (g.in_block.mp ((tagged.mp (g.walk_const hw hc)).mp (g.block_self _ _)))

theorem spread_insert (F : Finset E) (S : Finset V) (i : E) :
    g.spread F S ≤ g.spread (insert i F) S + 1 := by
  obtain ⟨B,hb,hi,he⟩ := g.separated F S
  let L := B.filter fun v => g.walk F v (g.ends i).1
  have hL : L ⊆ B := filter_subset _ _
  have hc : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv u hu
    exact hi _ (hL hv) _ (hL hu) (g.walk_trans (mem_filter.mp hv).2 (g.walk_symm (mem_filter.mp hu).2))
  have hInd : g.independent (insert i F) (B \ L) := by
    intro x hx y hy h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    obtain ⟨h3,h4⟩ := mem_sdiff.mp hy
    apply hi _ h1 _ h3
    by_contra hne
    have a : g.walk F x (g.ends i).2 := by
      by_contra hn
      exact hne (g.unaffected h (fun hw => h2 (mem_filter.mpr ⟨h1,hw⟩)) hn)
    have b : g.walk F y (g.ends i).2 := by
      by_contra hn
      exact hne (g.walk_symm (g.unaffected (g.walk_symm h)
        (fun hw => h4 (mem_filter.mpr ⟨h3,hw⟩)) hn))
    exact hne (g.walk_trans a (g.walk_symm b))
  have hh := g.separated_bound hInd (sdiff_subset.trans hb)
  rw [card_sdiff_of_subset hL] at hh
  omega

end
end R67.Net

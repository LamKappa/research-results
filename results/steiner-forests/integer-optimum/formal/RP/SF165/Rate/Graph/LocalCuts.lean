import RP.SF165.Rate.Graph.Visible
import RP.SF165.Rate.Graph.Outside
import RP.SF165.Rate.Graph.JointRank

/-! Small cuts after deleting h and every inner bridge. A supporting
step coordinate excludes every bridge outside the only touched block. -/
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h g i : E} {Z : Zone G h} {S : Finset V}

def Bare (v : E → M) (h : E) (A : Finset E) := ∀ e ∈ A, ¬Buddy v h e

theorem bare_local (c : Code G v) (hb : Bare v h (G.cut S))
    (hn : (visible v h (G.cut S)).card ≤ 3) :
    ∃ Z : Zone G h, (G.cut S).erase h = Z.along S := by
  obtain ⟨Z,hZ⟩ := one_zone c h S hn
  have aux : ∀ e ∈ G.cut S, e=h ∨ e ∈ Z.inside ∨ e ∈ spine v h := by
    intro e he
    by_cases ht : e=h
    · exact .inl ht
    by_cases hv : v e ∈ whole v h
    · exact .inr (.inr (mem_filter.mpr ⟨mem_univ _,
        fun h => (mem_rim.mp h).elim ht (hb _ he),hv⟩))
    exact .inr (.inl (hZ (visible_mem.mpr ⟨he,hv⟩)))
  have hloc := no_outside c aux
  refine ⟨Z,?_⟩
  ext e
  rw [mem_erase,Zone.mem_along]
  exact ⟨fun h => ⟨(hloc e h.2).resolve_left h.1,h.2⟩,
    fun h => ⟨(Zone.mem_inside.mp h.1).1,h.2⟩⟩

theorem erased_vis (c : Code G v) (hg : Z.Bridge v g) (S : Finset V) :
    (Z.along S).erase g ⊆ visible v h (G.cut S) := by
  intro i hi
  obtain ⟨hn,hu⟩ := mem_erase.mp hi
  obtain ⟨ha,hb⟩ := Zone.mem_along.mp hu
  exact visible_mem.mpr ⟨hb,fun he => hn (Zone.bridge_unique c ⟨ha,he⟩ hg)⟩

theorem vis_local (v : E → M) (he : (G.cut S).erase h=Z.along S) :
    visible v h (G.cut S) ⊆ Z.along S := by
  intro i hi
  have hn := visible_not_rim hi
  rw [← he]
  exact mem_erase.mpr ⟨fun e => hn (mem_rim.mpr (.inl e)),(mem_filter.mp hi).1⟩

theorem bare_h (c : Code G v) (hb : Bare v h (G.cut S))
    (hn : (visible v h (G.cut S)).card ≤ 3) (hh : h ∈ G.cut S) :
    (visible v h (G.cut S)).card = 3 ∧
    ∀ e ∈ visible v h (G.cut S),Strong G h e := by
  obtain ⟨Z,he⟩ := bare_local c hb hn
  have h₀ := c.zero S
  rw [← sum_erase_add _ _ hh,he] at h₀
  have h₁ := opposite.mp h₀
  have hf : ∀ g,¬ Z.Bridge v g := by
    intro g hg
    have he' : ∑ i ∈ Z.along (Z.nodes ∩ S),v i = v h := by rw [Z.along_restrict];exact h₁
    have ht : 4 ≤ ((Z.along S).erase g).card := by
      rcases Zone.split_or c inter_subset_left he' with h|h
      · simpa only [Z.along_restrict] using Zone.split_four c hg h
      simpa only [Z.along_flip,Z.along_restrict] using Zone.split_four c hg h
    exact (show 3 < 4 by decide).not_ge (ht.trans ((card_le_card (erased_vis c hg S)).trans hn))
  have hv : visible v h (G.cut S) = Z.along S := by
    apply Subset.antisymm (vis_local v he)
    intro i hi
    obtain ⟨h₁,h₂⟩ := Zone.mem_along.mp hi
    exact visible_mem.mpr ⟨h₂,fun hw => hf i ⟨h₁,hw⟩⟩
  rw [hv] at hn ⊢
  have hq := hn.antisymm (Zone.if_H c h₁)
  refine ⟨hq,?_⟩
  intro e hi
  refine ⟨Z,Zone.high_of_three c (inter_subset_left : Z.nodes ∩ S ⊆ Z.nodes) ?_ ?_ ?_⟩
  · rw [Z.along_restrict]; exact h₁
  · rw [Z.along_restrict];exact hq
  rw [Z.along_restrict];exact hi

theorem bare_away (c : Code G v) (hb : Bare v h (G.cut S))
    (h₀ : (G.cut S).Nonempty) (hn : (visible v h (G.cut S)).card ≤ 2) (hh : h ∉ G.cut S) :
    (visible v h (G.cut S)).card = 2 ∧
    ∀ e ∈ visible v h (G.cut S),¬ Strong G h e := by
  obtain ⟨Z,he⟩ := bare_local c hb (hn.trans (by decide))
  rw [erase_eq_of_notMem hh] at he
  have ht := c.three h₀
  obtain ⟨g,hg⟩ : ∃ g,Z.Bridge v g := by
    by_contra! hu
    have hs : G.cut S ⊆ visible v h (G.cut S) := by
      intro i hi
      exact visible_mem.mpr ⟨hi,fun hv =>
        hu i ⟨(Zone.mem_along.mp (he ▸ hi)).1,hv⟩⟩
    exact (show 2 < 3 by decide).not_ge (ht.trans ((card_le_card hs).trans hn))
  have hq := card_le_card (erased_vis c hg S)
  have hi : (Z.along S).card ≤ ((Z.along S).erase g).card + 1 := by
    by_cases h' : g ∈ Z.along S
    · rw [card_erase_of_mem h'];omega
    rw [erase_eq_of_notMem h'];omega
  rw [he] at ht
  refine ⟨by omega,?_⟩
  intro e he' hx
  have hu : e ∈ Z.along S := he ▸ (visible_mem.mp he').1
  exact Zone.no_bridge_high c hg ((strong_iff (Zone.mem_along.mp hu).1).mp hx)

end
end R65.Rate.Graph

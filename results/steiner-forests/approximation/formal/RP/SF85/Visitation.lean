import RP.SF85.VisibleCash
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

theorem limited (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hf : a.frames J I H) (ht : a.pertains c J r U) (hx : e₁ ∈ a.labelEdges J U)
    (hne : e₁ ∉ a.inner J I) :
    g.width H (Net.tag U) ≤ 1 := by
  have hs : g.crossingSet H (Net.tag U) ⊆ (g.crossingSet F (Net.tag U)).erase e₁ := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    have h₁ : e ∈ a.inner J I := (mem_union.mp (hf.2.1 he)).resolve_left
      (fun hp => hj (sub_eq_zero.mpr (a.locked hr hu e hp)))
    exact mem_erase.mpr ⟨fun h => hne (h ▸ h₁),
      mem_filter.mpr ⟨tree_sub (mem_filter.mp h₁).1,hj⟩⟩
  have h0 := card_le_card hs
  rw [card_erase_of_mem (a.label_sub J U hx)] at h0
  exact h0.trans (Nat.sub_le_sub_right ht.2.2.1 1)

omit [DecidableEq D] in
theorem short_walk (hf : a.frames J I H) (hs : g.width H (Net.tag U)≤1)
    (hx : x ∈ U) (hy : y ∈ U) (hw : g.walk (P ∪ a.inner J I) x y)
    (he : ∀ v ∈ U, a.purse J I H v < window*g.publicTime P h i) :
    (prepaid g P).within x y (window*g.publicTime P h i) := by
  have hw' := hf.2.2 _ _ hw
  obtain ⟨v,hv,h1⟩ := (prepaid g P).pay_large hf.1 hs hw' hx hy
  exact ⟨g.path H x y,g.path_walk hf.1 hw',h1.trans ((a.actual_floor J I H v).trans
    (he _ hv).le)⟩

theorem local_one (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hf : a.frames J I H) (ht : a.pertains c J r U)
    (hi : word g U ∈ I) (he₁ : e₁ ∈ a.labelEdges J U) (hne : e₁ ∉ a.inner J I) :
    ∃ v ∈ U, window*g.publicTime P h (word g U) ≤ a.purse J I H v := by
  by_contra! hsmall
  obtain ⟨x,hx,hx'⟩ := a.inner_pin hu hr ht.1
  have hs := a.limited hr hu hf ht he₁ hne
  let i := word g U
  let G := a.rootSpan J i
  let E₀ := P ∪ a.inner J I
  let R := (G ∩ E₀).filter (fun e => g.jump (Net.tag U) e=0)
  let W := g.block R x
  have hR : g.closed R (Net.tag U) := fun _ he => sub_eq_zero.mp (mem_filter.mp he).2
  have hV : W ⊆ U := fun _ hy =>
    (Net.tagged.mp (g.walk_const (g.in_block.mp hy) hR)).mpr hx
  have hg : G ⊆ P ∪ tree g P F J := by
    apply union_subset_union (Subset.refl _)
    exact union_subset (fun _ he => a.includes (a.trunk_sub J ∅ he)) (a.roads ht.1)
  have hK : g.crossingSet G (Net.tag W) ⊆ g.crossingSet E₀ (Net.tag U) := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    obtain ⟨y,hy,hye⟩ : ∃ y ∈ W, g.edgeEnd e y := by
      by_cases hy : (g.ends e).1 ∈ W
      · exact ⟨_,hy,Or.inl rfl⟩
      by_cases hy' : (g.ends e).2 ∈ W
      · exact ⟨_,hy',Or.inr rfl⟩
      exact (hj (by simp [Net.jump,Net.tag,hy,hy'])).elim
    have h₀ : e ∈ E₀ := by
      rcases mem_union.mp (hg he) with hp|ht
      · exact mem_union_left _ hp
      by_contra hn
      have h₁ := g.walk_symm (g.in_block.mp hy)
      have h₂ : a.touched J i e :=
        ⟨he,x,y,hx',hye,g.lift_walk h₁ (fun _ h => (mem_inter.mp (mem_filter.mp h).1).1),
          a.short_walk hf hs hx (hV hy)
            (g.lift_walk h₁ (fun _ h => (mem_inter.mp (mem_filter.mp h).1).2)) hsmall⟩
      have hv : e ∉ a.inner J I := fun hp => hn (mem_union_right _ hp)
      exact (hsmall y (hV hy)).not_ge <| (a.visible_length J hi h₂ ht hv).trans
        (a.long_claim hye ht hv H)
    refine mem_filter.mpr ⟨h₀,fun h => hj (sub_eq_zero.mpr ?_)⟩
    exact g.const_part (g.mem_parts R x) e (mem_filter.mpr ⟨mem_inter.mpr ⟨he,h₀⟩,h⟩)
  have ht' := a.kept_inside hr hu ht hx' (g.block_self R x) hV hK he₁
  have hj := (mem_filter.mp (a.label_sub J U he₁)).2
  exact hne ((mem_union.mp ht').resolve_left
    (fun he => hj (sub_eq_zero.mpr (a.locked hr hu _ he))))
end Docket
end Era
end
end R85

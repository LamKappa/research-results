import RP.SF165.Supply.Bad

/-! Choose at most one additional available edge per protected
dimension. Its cut equation is independent of the choice of the old
color because its two endpoints already lie in the same tree. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

open R65.Supply.Pins (Task Material material graph ship add Identifies)
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    [DecidableEq D] [Fintype D] [QCode V] [QCode D] [QCode E]
    {g : Net V E D} {P F A W Z L : Finset E} {B : Finset (Mask D)}
    {R H : Finset D} {X J U : Finset V} {T K C K₀ : Finset (Material E D)}
    {e f : Material E D} {d : D} {x y : V} {m l : V → Bit} {z z' i j : Mask D}

variable {w : Material E D → ℕ} {G : Finset (Material E D)}

theorem corrections (h : Ordered (graph g P H) G w T) (hc : checks g P H R B G) :
    ∃ C ⊆ G,C.card ≤ dim (rows id B) ∧ checks g P H R B (T ∪ C) := by
  let badAt := fun C => bad g P H R B (T ∪ C)
  let r := dim (rows id B)
  let family := G.powerset.filter fun C => C.card+dim (badAt C) ≤ r
  have h₀ : (∅ : Finset (Material E D)) ∈ family := by
    have hs : badAt ∅ ≤ rows id B := fun _ hv => hv.1
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      by rw [card_empty,zero_add];exact dim_mono hs⟩
  obtain ⟨C,hC,hl⟩ := exists_min_image family (fun C => dim (badAt C)) ⟨∅,h₀⟩
  obtain ⟨hs,hr⟩ := mem_filter.mp hC
  have hsub := mem_powerset.mp hs
  refine ⟨C,hsub,(Nat.le_add_right ..).trans hr,?_⟩
  intro z hz
  obtain ⟨hm,l,he,ht⟩ := hz
  by_contra hn
  have hu : ¬obey g P H G z l := fun h' => hn (hc _ ⟨hm,l,he,h'⟩)
  unfold obey at hu
  push Not at hu
  obtain ⟨e,he',hh⟩ := hu
  have ha : badAt (insert e C) < badAt C := by
    refine lt_of_le_not_ge
      (bad_antitone (union_subset_union (Subset.refl T) (subset_insert ..))) ?_
    intro hd
    have hm' : z ∈ badAt C := ⟨hm,l,he,ht⟩
    obtain ⟨_,m,_,hm₀⟩ := hd hm'
    have ha := same_jump (ht.sub subset_union_left) (hm₀.sub subset_union_left) (h.links he')
    exact hh (ha.trans (hm₀ _ (mem_union_right _ (mem_insert_self ..))))
  have hd : dim (badAt (insert e C)) < dim (badAt C) := Submodule.finrank_lt_finrank_of_lt ha
  apply hd.not_ge
  apply hl
  have := card_insert_le e C
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he' hsub),by omega⟩

structure Kernel (g : Net V E D) (P : Finset E) (H R : Finset D)
    (B : Finset (Mask D)) (K : Finset (Material E D)) : Prop where
  certified : checks g P H R B K
  precise : ∀ e ∈ K,¬checks g P H R B (K.erase e)

theorem minimal (hc : checks g P H R B G) : ∃ K ⊆ G,Kernel g P H R B K := by
  let active := G.powerset.filter (checks g P H R B)
  have he : G ∈ active := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩
  obtain ⟨K,hk,hm⟩ := exists_min_image active Finset.card ⟨_,he⟩
  obtain ⟨hs,h₀⟩ := mem_filter.mp hk
  have hsub := mem_powerset.mp hs
  refine ⟨K,hsub,h₀,fun e he ht => ?_⟩
  exact (hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans hsub),ht⟩)).not_gt
    (card_lt_card (erase_ssubset he))

theorem Kernel.no_single (h : Kernel g P H R B K)
    (hl : ∀ d ∈ R,g.sig l d=0) (he : e ∈ K) (hj : (graph g P H).jump l e≠0) :
    ∃ f ∈ K,(graph g P H).jump l f≠0 ∧ f ≠ e := by
  by_contra! hx
  apply h.precise e he
  rintro z ⟨hz,m,hR,ho⟩
  by_cases hm : (graph g P H).jump m e=coordinate z e
  · apply h.certified z ⟨hz,m,hR,?_⟩
    intro f hf
    by_cases hu : f=e
    · exact hu.symm ▸ hm
    exact ho _ (mem_erase.mpr ⟨hu,hf⟩)
  apply h.certified z ⟨hz,m+l,?_,?_⟩
  · intro d hd
    have hq : g.sig (m+l) d=g.sig m d+g.sig l d := by
      simp only [R67.Net.sig,Pi.add_apply];abel
    rw [hq,hl _ hd,add_zero,hR _ hd]
  intro f hf
  rw [jump_add]
  by_cases hu : f=e
  · subst f
    rw [(bit_cases _).resolve_left hj]
    rcases bit_cases ((graph g P H).jump m e) with h₁|h₁ <;>
      rcases bit_cases (coordinate z e) with h₂|h₂ <;>
      rw [h₁,h₂] at hm ⊢ <;> first | contradiction | decide
  rw [show (graph g P H).jump l f=0 from not_not.mp (fun h => hu (hx _ hf h)),
    add_zero,ho _ (mem_erase.mpr ⟨hu,hf⟩)]

end
end R65.Supply.Activation

import RP.SF165.Supply.Forest

/-! Pruning an actual forest down to marked vertices. Every remaining
component which has an edge contains a mark. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    {g : Net V E D} {F K T A B : Finset E} {w : E → ℕ}
    {e e₁ e₂ : E} {x y z : V} {U W X S : Finset V} {l : V → Bit}

def connects (g : Net V E D) (F K : Finset E) (X : Finset V) :=
  ∀ x ∈ X,∀ y ∈ X,g.walk F x y → g.walk K x y

structure Stem (g : Net V E D) (F T : Finset E) (X : Finset V) : Prop where
  parent : g.forest F
  sub : T ⊆ F
  joins : connects g F T X
  used : g.coversEdges T X

omit [DecidableEq V] [Fintype V] in
theorem prune (g : Net V E D) (hf : g.forest F) (X : Finset V) :
    ∃ T,Stem g F T X := by
  let C := F.powerset.filter fun K => connects g F K X
  have he : F ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun _ _ _ _ h => h⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image C Finset.card ⟨F,he⟩
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp ht
  refine ⟨T,hf,hs,hc,?_⟩
  intro e he
  have hn : ¬ connects g F (T.erase e) X := fun h => (hm _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset e T).trans hs),h⟩)).not_gt
      (card_lt_card (erase_ssubset he))
  unfold connects at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,hxy,h'⟩ := hn
  exact ⟨(x,y),(g.users_mem hx hy (hc _ hx _ hy hxy)).mpr (g.in_path.mpr ⟨he,h'⟩)⟩

namespace Stem
variable (h : Stem g F T X)
include h

omit [DecidableEq V] [Fintype V] in
theorem forest : g.forest T := g.forest_sub h.parent h.sub

omit [Fintype V] in
theorem marked (hx : x ∈ g.vertices T) : ∃ v ∈ X,g.walk T x v := by
  obtain ⟨e,he,hu⟩ := g.mem_vertices.mp hx
  obtain ⟨⟨v,w⟩,hp⟩ := h.used e he
  obtain ⟨hv,hw,hρ⟩ := mem_filter.mp hp
  have hz := (g.path_origin hw hρ).2
  refine ⟨v,(mem_product.mp hv).1,?_⟩
  rcases hu with rfl|rfl
  · exact hz
  exact g.walk_trans (g.walk_symm (g.walk_edge he)) hz

omit [Fintype V] in
theorem contains (hx : x ∈ g.vertices T) (hy : y ∈ g.vertices T) (hw : g.walk F x y) :
    g.walk T x y := by
  obtain ⟨a,ha,hl⟩ := h.marked hx
  obtain ⟨b,hb,hr⟩ := h.marked hy
  have hab := g.walk_trans (g.walk_symm (g.lift_walk hl h.sub))
    (g.walk_trans hw (g.lift_walk hr h.sub))
  exact g.walk_trans hl (g.walk_trans (h.joins _ ha _ hb hab) (g.walk_symm hr))

omit [Fintype V] in
theorem essential (he : e ∈ F)
    (ha : ∃ x ∈ g.vertices T,g.walk (F.erase e) (g.ends e).1 x)
    (hb : ∃ y ∈ g.vertices T,g.walk (F.erase e) (g.ends e).2 y) : e ∈ T := by
  obtain ⟨x,hx,h₁⟩ := ha
  obtain ⟨y,hy,h₂⟩ := hb
  have hw := g.walk_trans (g.walk_symm (g.lift_walk h₁ (erase_subset ..)))
    (g.walk_trans (g.walk_edge he) (g.lift_walk h₂ (erase_subset ..)))
  have ht := h.contains hx hy hw
  by_contra hn
  have hs : T ⊆ F.erase e := fun t hh => mem_erase.mpr ⟨fun he => hn (he ▸ hh),h.sub hh⟩
  exact h.parent e he (g.walk_trans h₁ (g.walk_trans (g.lift_walk ht hs) (g.walk_symm h₂)))

end Stem
end
end R65.Supply.Activation

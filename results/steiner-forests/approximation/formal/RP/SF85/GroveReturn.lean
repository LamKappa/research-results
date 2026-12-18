import RP.SF85.FreshGrove
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

omit [Fintype V] [DecidableEq V] in
theorem through_prefix (hf : g.forest F) (_hu : g.walk F x u) (hx : g.between F x a u)
    (hs : g.SameUse F X C) (hint : g.path F x a ⊆ C)
    (hv : v ∈ X) (hu' : u ∈ X) (hw : g.walk F v u)
    (hn : ¬g.walk (F \ g.path F x a) v u) : g.walk (F \ g.path F x a) v x := by
  have h₀ : ¬Disjoint (g.path F v u) (g.path F x a) := fun hd =>
    hn (g.lift_walk (g.path_walk hf hw) (fun e he => mem_sdiff.mpr
      ⟨g.path_sub _ _ _ he,disjoint_left.mp hd he⟩))
  obtain ⟨i,hi,h⟩ := not_disjoint_iff.mp h₀
  have he := g.between_walk hx
  have ht : g.path F x a ⊆ g.path F v u :=
    fun _ hh => hs _ hv _ hu' hw _ (hint h) _ (hint hh) hi
  have hxvu := (g.segment_fits hf he hw ht h).1
  have hd := (g.both_halves hf hw hxvu).2.2.mono_right (g.between_sub hx)
  exact g.lift_walk (g.path_walk hf (g.between_walk hxvu)) fun _ h' =>
    mem_sdiff.mpr ⟨g.path_sub _ _ _ h',disjoint_left.mp hd h'⟩

namespace Grove
variable {g} (s : g.Grove F X U)
include s

omit [Fintype V] in
theorem anchored (hA : A ⊆ U) (ha : g.routesTo F X A) :
    g.bestOn F (X ∪ A) := by
  intro G hG
  apply s.best
  intro w hw
  obtain ⟨u,hu,h⟩ := ha w hw
  exact ⟨u,hA hu,hG _ (mem_union_left _ hw) _ (mem_union_right _ hu) h⟩

omit [Fintype V] s in
theorem to_anchor (ha : g.routesTo F X A) (hc : g.coversEdges F (X ∪ A))
    (hx : x ∈ g.sites F (X ∪ A)) : g.connectedTo F A x := by
  obtain ⟨v,hv,h⟩ := g.site_link hc hx
  rcases mem_union.mp hv with h₁|h₁
  · obtain ⟨u,hu,hh⟩ := ha _ h₁
    exact ⟨u,hu,g.walk_trans h hh⟩
  exact ⟨v,h₁,h⟩

theorem go_new (hA : A ⊆ U) (ha : g.routesTo F X A)
    (hu : u ∈ A) (hw : g.walk F x u) (hx : g.between F x a u)
    (hs : g.SameUse F (X ∪ A) C) (ht : g.path F x a ⊆ C)
    (hy : g.connectedTo F U y) (hn : ¬g.walk F x y) (hg : g.walk T x y) :
    g.bill (g.path F x a) ≤ g.bill T := by
  have hnew : g.routesTo (F \ g.path F x a ∪ T) X U := by
    intro v hv
    obtain ⟨r,hr,hv'⟩ := ha _ hv
    by_cases h : g.walk (F \ g.path F x a) v r
    · exact ⟨r,hA hr,g.lift_walk h subset_union_left⟩
    have h₀ : ¬Disjoint (g.path F v r) (g.path F x a) := fun hd =>
      h (g.lift_walk (g.path_walk s.forest hv') (fun e he => mem_sdiff.mpr
        ⟨g.path_sub _ _ _ he,disjoint_left.mp hd he⟩))
    obtain ⟨i,hi,h1⟩ := not_disjoint_iff.mp h₀
    have he := g.between_walk hx
    have hxv := g.walk_trans (g.walk_symm (g.path_origin he h1).2) (g.path_origin hv' hi).2
    have hr' : r = u := s.independent _ (hA hr) _ (hA hu)
      (g.walk_trans (g.walk_symm (g.walk_trans hxv hv')) hw)
    subst r
    have h2 := g.through_prefix s.forest hw hx hs ht (mem_union_left _ hv) (mem_union_right _ hu) hv' h
    obtain ⟨w,hw',hy⟩ := hy
    have h3 : g.walk (F \ g.path F x a) y w := by
      refine g.lift_walk (g.path_walk s.forest hy) fun i hi =>
        mem_sdiff.mpr ⟨g.path_sub _ _ _ hi,?_⟩
      exact fun hi' => hn (g.walk_trans (g.walk_symm (g.path_origin he hi').2) (g.path_origin hy hi).2)
    exact ⟨w,hw',g.walk_trans (g.lift_walk h2 subset_union_left)
      (g.walk_trans (g.lift_walk hg subset_union_right) (g.lift_walk h3 subset_union_left))⟩
  have hh := (s.best _ hnew).trans (g.union_le _ _)
  linarith only [hh,g.bill_diff (g.path_sub F x a)]
end Grove

end
end R85.Net


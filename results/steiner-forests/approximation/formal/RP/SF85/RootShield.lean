import RP.SF85.Shield
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

namespace Grove
variable {g} {D₀ R : ℚ} {hm : 1 ≤ D₀} (s : (g.boosted S D₀ hm).Grove F X U)
    (hA : A ⊆ U) (ha : g.routesTo F X A) (hc : g.coversEdges F (X ∪ A))
include s hA ha hc

theorem to_new (hr : g.RunIn F (X ∪ A) K a b) (hx : x ∈ g.vertices K)
    (hy : g.connectedTo F U y) (ht : g.within x y t) (hn : ¬g.walk F x y) :
    g.onRim x a b (D₀*t) := by
  have hx' : x ∈ g.sites F (X ∪ A) := mem_union_left _ (g.vertices_mono hr.sub hx)
  obtain ⟨u,hu,h₀⟩ := to_anchor ha hc hx'
  obtain ⟨T,hw,he⟩ := g.raise_path S hm ht
  obtain ⟨h1,h2,h3,h4⟩ := hr.halves s.forest hx
  have h0 (v) (hv : g.walk F x v) (hp : g.path F x v ⊆ K)
      (he' : g.between F x v u) : g.within x v (D₀*t) :=
    ⟨_,g.path_walk s.forest hv,(g.raised_bound _ _ hm).1.trans
      ((s.go_new hA ha hu h₀ he' hr.same hp hy hn hw).trans he)⟩
  exact (hr.exit_mark s.forest hc hx h₀ (mem_union_right _ hu)).imp (h0 _ h1 h3) (h0 _ h2 h4)

theorem guard (R : ℚ) : g.Guard F (X ∪ A) D₀ R := by
  apply (s.anchored hA ha).shield s.forest hc
  intro K a b hr x hx y hy t _ hh hn
  obtain ⟨u,hu,hw⟩ := to_anchor ha hc (mem_union_left _ hy)
  exact s.to_new hA ha hc hr hx ⟨u,hA hu,hw⟩ hh hn

theorem faces : g.Faces F (X ∪ A) U D₀ := by
  intro K a b hr x hx y hy t hh
  by_cases hw : g.walk F x y
  · obtain ⟨u,hu,h₀⟩ := to_anchor ha hc
      (show x ∈ g.sites F (X ∪ A) from mem_union_left _ (g.vertices_mono hr.sub hx))
    have he := s.independent y hy u (hA hu) (g.walk_trans (g.walk_symm hw) h₀)
    have h := hr.exit_mark s.forest hc hx hw (mem_union_right _ (he.symm ▸ hu))
    exact (s.anchored hA ha).closed_end s.forest hr hx hw h hh
  exact s.to_new hA ha hc hr hx ⟨y,hy,g.walk_self ..⟩ hh hw

end Grove

end
end R85.Net


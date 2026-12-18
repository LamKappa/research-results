import RP.SF85.RootFee
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

def sites (F : Finset E) (X : Finset V) := g.vertices F ∪ X
def bestOn (F : Finset E) (X : Finset V) :=
  ∀ G,g.retains F G X → g.bill F ≤ g.bill G

omit [Fintype V] in
theorem site_link (hc : g.coversEdges F X) (hx : x ∈ g.sites F X) :
    g.connectedTo F X x := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨e,he,hh⟩ := g.mem_vertices.mp h
    obtain ⟨⟨u,v⟩,h⟩ := hc _ he
    obtain ⟨h1,hw,hp⟩ := mem_filter.mp h
    have hz := (g.path_origin hw hp).2
    refine ⟨u,(mem_product.mp h1).1,?_⟩
    rcases hh with h|h
    · exact h.symm ▸ hz
    rw [h]; exact g.walk_trans (g.walk_symm (g.walk_edge he)) hz
  exact ⟨x,h,g.walk_self ..⟩

variable {g}

theorem Core.best (hq : g.Core Q A₀ fee₀) : g.bestOn Q (g.important A₀) := by
  intro T ht
  have hs : g.onNames A₀ T := fun d hd => ht _
    (g.important_ends hd).1 _ (g.important_ends hd).2 (hq.on _ hd)
  have he := hq.optimal _ hs
  unfold objective at he
  exact le_of_add_le_add_right (he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (g.spread_anti ht)) hq.nonneg)))

theorem Core.budget (hq : g.Core Q A₀ fee₀) (ht : g.onNames A₀ F) :
    g.bill Q ≤ g.bill F+fee₀*(g.important A₀).card := by
  refine le_trans (le_add_of_nonneg_right (mul_nonneg hq.nonneg (Nat.cast_nonneg _)))
    ((hq.optimal _ ht).trans (add_le_add le_rfl ?_))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) hq.nonneg

theorem Core.fusion (hq : g.Core Q A₀ fee₀)
    (hx : x ∈ g.sites Q (g.important A₀)) (hy : y ∈ g.sites Q (g.important A₀))
    (hw : g.within x y t) (ht : t < fee₀) : g.walk Q x y := by
  obtain ⟨a,ha,h1⟩ := g.site_link hq.span hx
  obtain ⟨b,hb,h2⟩ := g.site_link hq.span hy
  obtain ⟨F,hf,hc⟩ := hw
  by_contra hn
  have h3 : ¬g.walk Q a b := fun h => hn (g.walk_trans h1 (g.walk_trans h (g.walk_symm h2)))
  have h4 : g.walk (Q ∪ F) a b :=
    g.walk_trans (g.lift_walk (g.walk_symm h1) subset_union_left)
      (g.walk_trans (g.lift_walk hf subset_union_right) (g.lift_walk h2 subset_union_left))
  have h5 := g.spread_strict subset_union_left ha hb h3 h4
  have h6 : (g.spread (Q ∪ F) (g.important A₀):ℚ) + 1 ≤ g.spread Q (g.important A₀) :=
    by exact_mod_cast h5
  have h7 := hq.optimal (Q ∪ F) fun _ h => g.lift_walk (hq.on _ h) subset_union_left
  unfold objective at h7
  linarith only [g.union_le Q F,hc,ht,h7,mul_le_mul_of_nonneg_left h6 hq.nonneg]

omit [Fintype V] [DecidableEq V] in
theorem bestOn.straight (hq : g.bestOn Q X) (hf : g.forest Q)
    (hs : g.SameUse Q X C) (ha : g.walk Q x y) (hp : g.path Q x y ⊆ C) (ht : g.walk T x y) :
    g.bill (g.path Q x y) ≤ g.bill T := by
  have h := (hq (Q \ g.path Q x y ∪ T)
    (fun _ hx _ hy hw => g.sameuse_switch hf hs hx hy hw ha hp ht)).trans (g.union_le _ _)
  linarith only [h,g.bill_diff (g.path_sub Q x y)]

end
end R85.Net


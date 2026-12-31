import RP.SF167.CoreControl
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

omit [Fintype V] [DecidableEq V] in
theorem segment_fits (hf : g.forest F) (h : g.walk F a b) (hw : g.walk F x y)
    (hs : g.path F a b ⊆ g.path F x y) (hi : i ∈ g.path F a b) :
    g.between F x a y ∧ g.between F x b y := by
  have ha : g.between F x a y :=
    g.walk_trans (g.walk_symm (g.path_contact hf hw (hs hi)).1)
      (g.lift_walk (g.path_contact hf h hi).1 hs)
  exact ⟨ha,g.walk_trans ha (g.lift_walk (g.path_walk hf h) hs)⟩

omit [Fintype V] [DecidableEq V] in
theorem reaches_edge (hw : g.walk F a b) (hi : i ∈ g.path F a b) (he : g.edgeEnd i x) :
    g.walk F x a := by
  have h := (g.path_origin hw hi).2
  rcases he with he|he
  · rw [he]; exact h
  rw [he]; exact g.walk_trans (g.walk_symm (g.walk_edge (g.path_sub _ _ _ hi))) h

theorem exits_to_start (hf : g.forest F) (h : g.walk F a b) (hw : g.walk F y z)
    (hs : g.path F a b ⊆ g.path F y z) (hi : i ∈ g.path F a b) (he : g.edgeEnd i x) :
    g.between F x a y ∨ g.between F x b y := by
  obtain ⟨ha,hb⟩ := g.segment_fits hf h hw hs hi
  have hx := g.reaches_edge h hi he
  have hy := g.walk_trans (g.between_walk ha) (g.walk_symm hx)
  rcases g.path_order hw ha hb with h1|h1
  · have hk := (g.sub_end hf hw ha hb h1 hi he).1
    exact .inl (g.between_swap hf hy (g.subset_between hf (g.between_walk ha) hk))
  · rw [g.path_symm F a b] at hi
    have hk := (g.sub_end hf hw hb ha h1 hi he).1
    exact .inr (g.between_swap hf hy (g.subset_between hf (g.between_walk hb) hk))

omit [Fintype V] [DecidableEq V] in
theorem user_exists (hc : g.coversEdges F X) (hi : i ∈ F) :
    ∃ u ∈ X,∃ v ∈ X,g.walk F u v ∧ i ∈ g.path F u v := by
  obtain ⟨⟨u,v⟩,h⟩ := hc _ hi
  obtain ⟨h1,hw,he⟩ := mem_filter.mp h
  exact ⟨u,(mem_product.mp h1).1,v,(mem_product.mp h1).2,hw,he⟩

theorem exits_to_mark (hf : g.forest F) (hc : g.coversEdges F X)
    (h : g.walk F a b) (hs : g.SameUse F X (g.path F a b))
    (hi : i ∈ g.path F a b) (he : g.edgeEnd i x) (hw : g.walk F x y) (hy : y ∈ X) :
    g.between F x a y ∨ g.between F x b y := by
  obtain ⟨u,hu,v,hv,huv,hi'⟩ := g.user_exists hc (g.path_sub _ _ _ hi)
  have hyu := g.walk_trans (g.walk_symm hw) (g.reaches_edge huv hi' he)
  have hyv := g.walk_trans hyu huv
  rcases mem_union.mp (g.path_triangle F u y v hi') with h1|h1
  · rw [g.path_symm] at h1
    exact g.exits_to_start hf h hyu (fun _ hj => hs _ hy _ hu hyu _ hi _ hj h1) hi he
  exact g.exits_to_start hf h hyv (fun _ hj => hs _ hy _ hv hyv _ hi _ hj h1) hi he

end
end R67.Net

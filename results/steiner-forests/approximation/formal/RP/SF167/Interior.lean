import RP.SF167.StrandCount
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}


theorem before_end (hf : g.forest Q) (hw : g.walk Q a v)
    (hi : i ∈ g.path Q a v) (hx : g.edgeEnd i x) (hu : g.between Q a u v)
    (hn : i ∉ g.path Q a u) : g.path Q a u ⊆ g.path Q a x := by
  have hb := g.path_origin hw hi
  have hyt : g.path Q a (g.tip Q a i) ⊆ g.path Q a v := g.path_tip_sub hf hw hi
  have hyt' := g.subset_between hf (g.walk_symm (g.heel_connected hb).2) hyt
  have he : i ∈ g.path Q a (g.tip Q a i) :=
    (g.in_tip hf hb hb.1).mpr (Subset.refl _)
  have hs := (g.path_order hw hu hyt').resolve_right (fun h => hn (h he))
  intro j hj
  have hm := g.path_sub _ _ _ hj
  apply (g.face_path (g.walk_symm (g.between_walk (g.end_on hf hw hi hx)))).mp
  exact (g.across_third hf hb hm (fun h => hn (h.symm ▸ hj)) hx).mpr
    ((g.in_tip hf hb hm).mp (hs hj))

theorem sub_end (hf : g.forest Q) (hw : g.walk Q a v)
    (hu : g.between Q a u v) (hy : g.between Q a y v)
    (hs : g.path Q a u ⊆ g.path Q a y)
    (hi : i ∈ g.path Q u y) (hx : g.edgeEnd i x) :
    g.path Q a u ⊆ g.path Q a x ∧ g.path Q a x ⊆ g.path Q a y := by
  have hh := g.between_walk hy
  rw [g.path_delete hf (g.between_walk hu) hh hs] at hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact ⟨g.before_end hf hw (g.between_sub hy hi) hx hu hn,
    g.between_sub (g.end_on hf hh hi hx)⟩

theorem outer_end (hf : g.forest Q) (hw : g.walk Q a v)
    (hu : g.between Q a u v) (hy : g.between Q a y v)
    (hs : g.path Q a u ⊆ g.path Q a y)
    (hi : i ∈ g.path Q a v) (hx : g.edgeEnd i x)
    (hn : i ∉ g.path Q u y) :
    g.path Q a x ⊆ g.path Q a u ∨ g.path Q a y ⊆ g.path Q a x := by
  rw [g.path_delete hf (g.between_walk hu) (g.between_walk hy) hs] at hn
  by_cases he : i ∈ g.path Q a u
  · exact .inl (g.between_sub (g.end_on hf (g.between_walk hu) he hx))
  exact .inr (g.before_end hf hw hi hx hy (fun hm => hn (mem_sdiff.mpr ⟨hm,he⟩)))

theorem interval_exit_ordered (hf : g.forest Q) (hw : g.walk Q a v)
    (hu : g.between Q a u v) (hy : g.between Q a y v)
    (hs : g.path Q a u ⊆ g.path Q a y)
    (hi : i ∈ g.path Q u y) (hx : g.edgeEnd i x)
    (hj : j ∈ g.path Q a v) (hz : g.edgeEnd j z') (hn : j ∉ g.path Q u y) :
    g.between Q x u z' ∨ g.between Q x y z' := by
  obtain ⟨h1,h2⟩ := g.sub_end hf hw hu hy hs hi hx
  have hx' := g.walk_trans (g.between_walk hu) (g.between_walk (g.end_on hf
    (g.walk_trans (g.walk_symm (g.between_walk hu)) (g.between_walk hy)) hi hx))
  have hz' := g.between_walk (g.end_on hf hw hj hz)
  rcases g.outer_end hf hw hu hy hs hj hz hn with h|h
  · exact .inl (g.between_swap hf (g.walk_trans (g.walk_symm hz') hx')
      (g.mid_walk hf hz' h h1 (g.between_walk hu) hx'))
  exact .inr (g.mid_walk hf hx' h2 h (g.between_walk hy) hz')

theorem interval_exit (hf : g.forest Q) (hw : g.walk Q a v)
    (hu : g.between Q a u v) (hy : g.between Q a y v)
    (hi : i ∈ g.path Q u y) (hx : g.edgeEnd i x)
    (hj : j ∈ g.path Q a v) (hz : g.edgeEnd j z') (hn : j ∉ g.path Q u y) :
    g.between Q x u z' ∨ g.between Q x y z' := by
  rcases g.path_order hw hu hy with h|h
  · exact g.interval_exit_ordered hf hw hu hy h hi hx hj hz hn
  rw [g.path_symm Q u y] at hi hn
  exact (g.interval_exit_ordered hf hw hy hu h hi hx hj hz hn).symm


end
end R67.Net

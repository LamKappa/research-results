import RP.SF85.ExitMark
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

theorem exits_by_edge (hf : g.forest F) (hc : g.coversEdges F X)
    (h : g.walk F a b) (hs : g.SameUse F X (g.path F a b))
    (hi : i ∈ g.path F a b) (he : g.edgeEnd i x) (hw : g.walk F x y)
    (hj : j ∈ F) (hy : g.edgeEnd j y) (hn : j ∉ g.path F a b) :
    g.between F x a y ∨ g.between F x b y := by
  obtain ⟨u,hu,v,hv,huv,hi'⟩ := g.user_exists hc hj
  by_cases hk : i ∈ g.path F u v
  · obtain ⟨ha,hb⟩ := g.segment_fits hf h huv
      (fun _ hj => hs _ hu _ hv huv _ hi _ hj hk) hi
    exact g.interval_exit hf huv ha hb hi he hi' hy hn
  have hyu := g.reaches_edge huv hi' hy
  have hxu := g.walk_trans hw hyu
  have ht : Disjoint (g.path F y u) (g.path F a b) := by
    have hp := (g.both_halves hf huv (g.end_on hf huv hi' hy)).1
    rw [g.path_symm F y u]
    exact disjoint_left.mpr fun _ hv' hj => hk (hs u hu v hv huv _ hj _ hi (hp hv'))
  have hsub (z) (hh : g.between F x z u) (h₁ : g.path F x z ⊆ g.path F a b) :
      g.between F x z y := by
    refine g.subset_between hf (g.between_walk hh) ?_
    intro e he'
    exact (mem_union.mp (g.path_triangle F x y u (g.between_sub hh he'))).resolve_right
      (fun hm => disjoint_left.mp ht hm (h₁ he'))
  obtain ⟨h1,h2,_⟩ := g.both_halves hf h (g.end_on hf h hi he)
  rw [g.path_symm F a x] at h1
  exact (g.exits_to_mark hf hc h hs hi he hxu hu).imp (fun hh => hsub _ hh h1)
    (fun hh => hsub _ hh h2)

omit [Fintype V] [DecidableEq V] in
theorem prefix_detour (hf : g.forest F) (hw : g.walk F x y)
    (ha : g.between F x a y) (ht : g.walk T x y) :
    g.walk (F \ g.path F x a ∪ T) x a := by
  have h1 := (g.both_halves hf hw ha).2.2
  have h2 := g.walk_trans (g.walk_symm (g.between_walk ha)) hw
  exact g.walk_trans (g.lift_walk ht subset_union_right)
    (g.lift_walk (g.walk_symm (g.path_walk hf h2)) fun e he =>
      mem_union_left _ (mem_sdiff.mpr ⟨g.path_sub _ _ _ he,disjoint_right.mp h1 he⟩))

variable {g}

omit [Fintype V] [DecidableEq V] in
theorem bestOn.prefix (hb : g.bestOn F X) (hf : g.forest F) (hw : g.walk F x y)
    (ha : g.between F x a y) (hs : g.SameUse F X C) (hp : g.path F x a ⊆ C)
    (ht : g.walk T x y) : g.bill (g.path F x a) ≤ g.bill T := by
  let J := F \ g.path F x a ∪ T
  have h1 := g.prefix_detour hf hw ha ht
  have hr : g.retains F J X := by
    intro z hz u hu h
    exact g.lift_walk (g.sameuse_switch hf hs hz hu h (g.between_walk ha) hp h1)
      (union_subset subset_union_left (Subset.refl _))
  have h2 := (hb _ hr).trans (g.union_le _ _)
  linarith only [h2,g.bill_diff (g.path_sub F x a)]

end
end R85.Net


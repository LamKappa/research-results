import RP.SF167.TreeLabels
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

namespace Trim
variable {z : V → ℚ} {f : V → ℚ → ℚ} {c c' : ℚ}


structure Leaf (F : Finset E) (x v : V) (i : E) : Prop where
  edge : i ∈ F
  relative : g.ends i=(x,v) ∨ g.ends i=(v,x)
  distinct : x≠v
  unique : ∀ j ∈ F, g.edgeEnd j x → j=i

theorem take_leaf (hf : g.forest F) (hn : F.Nonempty) : ∃ x v i, Leaf g F x v i := by
  obtain ⟨e,he⟩ := hn
  have hx : (g.vertices F).Nonempty := ⟨_,(g.vertices_pair he).1⟩
  obtain ⟨x,hx,hc⟩ := g.leaf_vertex hf (Subset.refl _) hx
  obtain ⟨i,hi,he⟩ := g.mem_vertices.mp hx
  have ht (j) (hj : j ∈ F) (he' : g.edgeEnd j x) : j=i :=
    card_le_one.mp hc j (mem_filter.mpr ⟨hj,he'⟩) i (mem_filter.mpr ⟨hi,he⟩)
  rcases he with rfl|rfl
  · exact ⟨_,_,_,hi,.inl rfl,g.forest_neq hf hi,ht⟩
  exact ⟨_,_,_,hi,.inr rfl,(g.forest_neq hf hi).symm,ht⟩

namespace Leaf
variable {g} (h : Leaf g F x v i)
include h
omit [Fintype V] [DecidableEq E] in
theorem points (hs : g.vertices F ⊆ A) : x ∈ A ∧ v ∈ A := by
  have h1 := hs (g.vertices_pair h.edge).1
  have h2 := hs (g.vertices_pair h.edge).2
  rcases h.relative with he|he <;> rw [he] at h1 h2 <;> exact ⟨by assumption,by assumption⟩

omit [Fintype V] in
theorem remain (hs : g.vertices F ⊆ A) : g.vertices (F.erase i) ⊆ A.erase x := by
  intro w hw
  obtain ⟨j,hj,he⟩ := g.mem_vertices.mp hw
  obtain ⟨hn,hm⟩ := mem_erase.mp hj
  exact mem_erase.mpr ⟨fun h1 => hn (h.unique j hm (h1 ▸ he)),
    hs (g.mem_vertices.mpr ⟨j,hm,he⟩)⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem fee (z : V → ℚ) : saving g z i = pairFee (g.cost i) (z x) (z v) := by
  rcases h.relative with he|he
  · rw [saving,he]
  rw [saving,he];exact pairFee_flip _ _ _

omit [Fintype V] in
theorem split (hs : g.vertices F ⊆ A) (f : V → ℚ → ℚ) (z : V → ℚ) :
    forestCost g A F f z =
      forestCost g (A.erase x) (F.erase i) f z + (f x (z x) + pairFee (g.cost i) (z x) (z v)) := by
  unfold forestCost
  rw [← add_sum_erase A _ (h.points hs).1,← add_sum_erase F _ h.edge,h.fee]
  ring

omit [Fintype V] in
theorem old (z : V → ℚ) (c : ℚ) (A : Finset V) (f : V → ℚ → ℚ) :
    forestCost g (A.erase x) (F.erase i) f (Function.update z x c) =
      forestCost g (A.erase x) (F.erase i) f z := by
  unfold forestCost
  refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro w hw
    rw [Function.update_of_ne (mem_erase.mp hw).1]
  intro j hj
  obtain ⟨hn,he⟩ := mem_erase.mp hj
  have h1 : (g.ends j).1≠x := fun hh => hn (h.unique _ he (.inl hh.symm))
  have h2 : (g.ends j).2≠x := fun hh => hn (h.unique _ he (.inr hh.symm))
  rw [saving,Function.update_of_ne h1,Function.update_of_ne h2]
  rfl

end Leaf
end Trim

end
end R67.Net

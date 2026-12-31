import RP.SF165.Stop.Pendant

/-! There is no shortcut through a private leaf. A successful claim at
such a leaf necessarily traverses its own pendant ID. -/

namespace R65.Stop.Leaf
noncomputable section
open Finset R67 R67.Net R67.Net.Band
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F : Finset E} {S B U : Finset V} {x y : V}
    {p q : V → ℚ} {M : Finset (E ⊕ V)} {Z : Finset (V ⊕ V)}

def real : V ⊕ V → V := Sum.elim id id

theorem project {a b : V ⊕ V} (h : (graph g p q).walk M a b) :
    g.walk M.toLeft (real a) (real b) := by
  apply g.walk_iff_cut.mpr
  intro l hl
  apply (graph g p q).walk_const (l:=l ∘ real) h
  rintro (e|x) he
  · exact hl _ (mem_toLeft.mpr he)
  rfl

theorem pendant {a : V ⊕ V} (h : (graph g p q).walk M a (.inr x))
    (hne : a ≠ .inr x) : x ∈ M.toRight := by
  by_contra hn
  have hz : (graph g p q).closed M (tag {Sum.inr x}) := by
    rintro (e|y) hy
    · simp [tag,graph]
    have hyx : y ≠ x := fun he => hn (he ▸ mem_toRight.mpr hy)
    simp [tag,graph,hyx]
  exact hne (mem_singleton.mp ((tagged.mp ((graph g p q).walk_const h hz)).mpr
    (mem_singleton_self _)))

theorem included (h : g.walk F x y) (p q : V → ℚ) (B : Finset V) :
    (graph g p q).walk (attach F B) (.inl x) (.inl y) := by
  apply (graph g p q).walk_iff_cut.mpr
  intro l hl
  exact g.walk_const h (l:=fun u => l (.inl u)) (fun e he => hl _ (inl_mem_disjSum.mpr he))

theorem reaches (hf : F ⊆ N) (hw : ∀ v ∈ B, g.walk F x v)
    (h : ∀ v ∈ B, q v ≤ p v) :
    (graph g p q).rooted (attach N univ) (.inl x) (insert (.inl x) (leaves B))
      (g.bill F + (∑ v ∈ B, p v) - ∑ v ∈ B, q v) := by
  refine ⟨attach F B,?_,(bill_attached g F B h).le,?_⟩
  · rintro (e|y) he
    · exact inl_mem_disjSum.mpr (hf (inl_mem_disjSum.mp he))
    exact inr_mem_disjSum.mpr (mem_univ _)
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact walk_self ..
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  exact walk_trans _ (included (hw y hy) p q B)
    ((graph g p q).walk_edge (inr_mem_disjSum.mpr hy))

end
end R65.Stop.Leaf

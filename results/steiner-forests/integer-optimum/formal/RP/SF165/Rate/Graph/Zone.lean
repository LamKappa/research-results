import RP.SF165.Rate.Graph.Walls

/-! A block is represented by the two consecutive shores that contain it
between them. There is no assumption on distinctness of port vertices. -/
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V] [Fintype E]
  {G : Ends V E} {v : E → M} {h : E} {S T : Finset V}

@[ext] structure Zone (G : Ends V E) (h : E) where
  L : Finset V
  R : Finset V
  lower : L = ∅ ∨ Shore G h L
  upper : R = G.verts ∨ Shore G h R
  less : L ⊂ R
  consecutive : ∀ S, Shore G h S → S ⊆ L ∨ R ⊆ S

namespace Zone
def nodes (Z : Zone G h) := Z.R \ Z.L
@[simp] theorem mem_nodes {Z : Zone G h} {x : V} :
    x ∈ Z.nodes ↔ x ∈ Z.R ∧ x ∉ Z.L := mem_sdiff
theorem top_sub (Z : Zone G h) : Z.R ⊆ G.verts := by
  rcases Z.upper with h|h
  · rw [h]
  exact h.sub
theorem nodes_sub (Z : Zone G h) : Z.nodes ⊆ G.verts :=
  sdiff_subset.trans Z.top_sub
theorem ne (Z : Zone G h) : Z.nodes.Nonempty := by
  obtain ⟨x,hx,hn⟩ := not_subset.mp Z.less.2
  exact ⟨x,mem_nodes.mpr ⟨hx,hn⟩⟩

theorem l_not_right (Z : Zone G h) : G.b h ∉ Z.L := by
  rcases Z.lower with e|e
  · simp [e]
  exact e.right
theorem r_left (Z : Zone G h) : G.a h ∈ Z.R := by
  rcases Z.upper with e|e
  · rw [e]; exact G.a_mem _
  exact e.left

theorem same (Z : Zone G h) {x y : V} (hx : x ∈ Z.nodes) (hy : y ∈ Z.nodes)
    (hs : Shore G h S) : x ∈ S ↔ y ∈ S := by
  obtain ⟨a,b⟩ := mem_nodes.mp hx
  obtain ⟨c,d⟩ := mem_nodes.mp hy
  rcases Z.consecutive _ hs with h|h
  · exact iff_of_false (fun m => b (h m)) (fun m => d (h m))
  exact iff_of_true (h a) (h c)

theorem eq_of_shared {Z U : Zone G h} {x : V} (hx : x ∈ Z.nodes) (hu : x ∈ U.nodes) :
    Z = U := by
  have le {A B : Zone G h} (ha : x ∈ A.nodes) (hb : x ∈ B.nodes) :
      A.L ⊆ B.L ∧ B.R ⊆ A.R := by
    constructor
    · rcases A.lower with eq|hs
      · rw [eq]; exact empty_subset _
      exact (B.consecutive _ hs).resolve_right fun h => (mem_nodes.mp ha).2 (h (mem_nodes.mp hb).1)
    rcases A.upper with eq|hs
    · rw [eq]; exact B.top_sub
    exact (B.consecutive _ hs).resolve_left fun h => (mem_nodes.mp hb).2 (h (mem_nodes.mp ha).1)
  exact Zone.ext (Subset.antisymm (le hx hu).1 (le hu hx).1)
    (Subset.antisymm (le hu hx).2 (le hx hu).2)

instance [Fintype V] : Finite (Zone G h) :=
  Finite.of_injective (fun z : Zone G h => (z.L,z.R))
    (fun _ _ he => Zone.ext (congrArg Prod.fst he) (congrArg Prod.snd he))

end Zone

theorem Code.block (c : Code G v) (h : E) {x : V} (hx : x ∈ G.verts) :
    ∃ Z : Zone G h, x ∈ Z.nodes := by
  let A := insert ∅ ((shores G h).filter fun S => x ∉ S)
  let B := insert G.verts ((shores G h).filter fun S => x ∈ S)
  obtain ⟨L,hL,hmax⟩ := A.exists_max_image Finset.card (insert_nonempty ..)
  obtain ⟨R,hR,hmin⟩ := B.exists_min_image Finset.card (insert_nonempty ..)
  have lo : (L = ∅ ∨ Shore G h L) ∧ x ∉ L := by
    simp only [A,mem_insert,mem_filter,mem_shores] at hL
    rcases hL with rfl|ho
    · simp
    exact ⟨.inr ho.1,ho.2⟩
  have hi : (R = G.verts ∨ Shore G h R) ∧ x ∈ R := by
    simp only [B,mem_insert,mem_filter,mem_shores] at hR
    rcases hR with rfl|ho
    · exact ⟨.inl rfl,hx⟩
    exact ⟨.inr ho.1,ho.2⟩
  have le : L ⊂ R := by
    have hn : ¬ R ⊆ L := fun h => lo.2 (h hi.2)
    refine ⟨?_,hn⟩
    rcases lo.1 with e|a
    · rw [e]; exact empty_subset _
    rcases hi.1 with e|b
    · rw [e]; exact a.sub
    exact (c.chain a b).resolve_right hn
  refine ⟨⟨L,R,lo.1,hi.1,le,?_⟩,Zone.mem_nodes.mpr ⟨hi.2,lo.2⟩⟩
  intro S hs
  by_cases hv : x ∈ S
  · right
    have hb : S ∈ B :=
      mem_insert_of_mem (mem_filter.mpr ⟨mem_shores.mpr hs,hv⟩)
    have hsub : S ⊆ R ∨ R ⊆ S := by
      rcases hi.1 with e|a
      · exact .inl (e.symm ▸ hs.sub)
      exact c.chain hs a
    rcases hsub with h1|h1
    · rw [eq_of_subset_of_card_le h1 (hmin S hb)]
    exact h1
  left
  have ha : S ∈ A := mem_insert_of_mem (mem_filter.mpr ⟨mem_shores.mpr hs,hv⟩)
  have hsub : L ⊆ S ∨ S ⊆ L := by
    rcases lo.1 with e|a
    · exact .inl (e.symm ▸ empty_subset _)
    exact c.chain a hs
  rcases hsub with h1|h1
  · rw [eq_of_subset_of_card_le h1 (hmax S ha)]
  exact h1

end
end R65.Rate.Graph

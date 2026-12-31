import RP.SF165.Rate.Graph.Internal
import RP.SF165.Rate.Graph.Linear

namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M N : Type} [AddCommGroup M] [Module Bit M] [AddCommGroup N] [Module Bit N]
  [DecidableEq V] [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h e i j : E} {S T : Finset V}

omit [DecidableEq E] in
theorem Code.same_block (c : Code G v) {x y : V} (hx : x ∈ G.verts) (hy : y ∈ G.verts)
    (he : ∀ S,Shore G h S → (x ∈ S ↔ y ∈ S)) :
    ∃ Z : Zone G h,x ∈ Z.nodes ∧ y ∈ Z.nodes := by
  obtain ⟨Z,hZ⟩ := c.block h hx
  refine ⟨Z,hZ,Zone.mem_nodes.mpr ⟨?_,?_⟩⟩
  · rcases Z.upper with u|u
    · rw [u]; exact hy
    exact (he _ u).mp (Zone.mem_nodes.mp hZ).1
  rcases Z.lower with u|u
  · simp [u]
  exact fun h₀ => (Zone.mem_nodes.mp hZ).2 ((he _ u).mpr h₀)

theorem Zone.monochrome {Z : Zone G h} (c : Code G v) (hr : G.cut S ⊆ rim v h)
    {x y : V} (hx : x ∈ Z.nodes) (hy : y ∈ Z.nodes) : x ∈ S ↔ y ∈ S := by
  have aux {x y : V} (ha : x ∈ Z.nodes) (hb : y ∈ Z.nodes) (hi : x ∈ S) : y ∈ S := by
    by_contra ho
    have he := connected c (inter_subset_left : Z.nodes ∩ S ⊆ Z.nodes)
      ⟨x,mem_inter.mpr ⟨ha,hi⟩⟩ ⟨y,mem_sdiff.mpr ⟨hb,fun h => ho (mem_inter.mp h).2⟩⟩
    rw [Z.along_restrict] at he
    obtain ⟨e,he⟩ := he
    exact inside_not c (mem_along.mp he).1 (hr (mem_along.mp he).2)
  exact ⟨aux hx hy,aux hy hx⟩

def hits (G : Ends V E) (i : E) (x : V) := G.a i=x ∨ G.b i=x

omit [DecidableEq E] in
theorem hits_mem {x : V} (ht : hits G i x) : x ∈ G.verts := by
  rcases ht with ht|ht
  · exact ht ▸ G.a_mem _
  exact ht ▸ G.b_mem _

theorem hit_order (c : Code G v) (hs : Shore G h S) (ht : Shore G h T)
    (hi : i ∈ wall G h S) (hn : S ≠ T) {x : V} (hx : hits G i x) :
    x ∈ T ↔ S ⊆ T := by
  have hu : i ∉ G.cut T := fun hT => hn (c.same_wall hs ht hi
    (mem_wall.mpr ⟨(mem_wall.mp hi).1,hT⟩))
  have ho := G.outside.mp hu
  have hp := G.mem_cut.mp (mem_wall.mp hi).2
  constructor
  · intro h₀
    rcases c.chain hs ht with h₁|h₁
    · exact h₁
    have hb : G.a i ∈ T := by
      rcases hx with e|e
      · exact e.symm ▸ h₀
      exact ho.mpr (e.symm ▸ h₀)
    exact (hp (iff_of_true (h₁ hb) (h₁ (ho.mp hb)))).elim
  intro h₀
  have ha : G.a i ∈ T := by
    by_cases he : G.a i ∈ S
    · exact h₀ he
    exact ho.mpr (h₀ (by tauto))
  rcases hx with e|e
  · exact e ▸ ha
  exact e ▸ ho.mp ha

theorem hit_same (c : Code G v) (hs : Shore G h S) (hi : i ∈ wall G h S)
    (hj : j ∈ wall G h S) {x y : V} (hx : hits G i x) (hy : hits G j y)
    (he : x ∈ S ↔ y ∈ S) (hr : G.cut T ⊆ rim v h) : x ∈ T ↔ y ∈ T := by
  have eq (U) (hu : Shore G h U) : x ∈ U ↔ y ∈ U := by
    by_cases ht : S=U
    · subst U;exact he
    exact (hit_order c hs hu hi ht hx).trans (hit_order c hs hu hj ht hy).symm
  obtain ⟨_,h₁,h₂⟩ := c.same_block (hits_mem hx) (hits_mem hy) eq
  exact Zone.monochrome c hr h₁ h₂

theorem crossing_pair (c : Code G v) (hr : G.cut T ⊆ rim v h) (he : v i+v j=v h)
    (hi : i ∈ G.cut T) : j ∈ G.cut T := by
  obtain ⟨S,hs,hS⟩ := c.buddy_shore he
  have ha : i ∈ wall G h S := by rw [hS]; simp
  have hb : j ∈ wall G h S := by rw [hS]; simp
  have hu := G.mem_cut.mp (mem_wall.mp ha).2
  have hv := G.mem_cut.mp (mem_wall.mp hb).2
  apply G.mem_cut.mpr
  have hx := G.mem_cut.mp hi
  by_cases h₀ : G.a i ∈ S ↔ G.a j ∈ S
  · have h₁ := hit_same c hs ha hb (.inl rfl) (.inl rfl) h₀ hr
    have h₂ := hit_same c hs ha hb (.inr rfl) (.inr rfl) (by tauto) hr
    tauto
  have h₁ := hit_same c hs ha hb (.inl rfl) (.inr rfl) (by tauto) hr
  have h₂ := hit_same c hs ha hb (.inr rfl) (.inl rfl) (by tauto) hr
  tauto

end
end R65.Rate.Graph

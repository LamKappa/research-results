import RP.SF167.Fundamental
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}


/-- All edge IDs partEdges by an old block, restricted to I. -/
def partEdges (F I : Finset E) (U : Finset V) := I.filter fun i => g.block F (g.ends i).1 = U
theorem owned_sub (F I : Finset E) (U : Finset V) : g.partEdges F I U ⊆ I := filter_subset _ _
theorem owned_mono (h : I ⊆ F) (T : Finset E) (U : Finset V) :
    g.partEdges T I U ⊆ g.partEdges T F U := filter_subset_filter _ h

theorem owners (hi : I ⊆ F) (he : i ∈ g.partEdges F I U) :
    (g.ends i).1 ∈ U ∧ (g.ends i).2 ∈ U := by
  obtain ⟨hm,h⟩ := mem_filter.mp he
  rw [← h]
  exact ⟨g.block_self _ _,g.in_block.mpr (g.walk_symm (g.walk_edge (hi hm)))⟩

theorem owned_bill (F I : Finset E) :
    ∑ U ∈ g.parts F, g.bill (g.partEdges F I U) = g.bill I :=
  sum_fiberwise_of_maps_to (fun i _ => g.mem_parts F (g.ends i).1) g.cost

theorem all_faces (x y a : V) (hw : g.walk (F \ T) x y) (hr : R ⊆ T) :
    Split.Same (g.face F a) R x y := by
  intro i hi
  apply tagged.mp
  apply g.walk_const hw
  intro j hj
  obtain ⟨hf,ht⟩ := mem_sdiff.mp hj
  exact g.face_closed _ _ _ _ (mem_erase.mpr ⟨fun eq => ht (eq.symm ▸ hr hi),hf⟩)

/-- If all removed tree cuts agree on the pair, the original walk has
zero coefficient on each removed ID. -/
theorem piece (hf : g.forest F) (hxy : g.walk F x y) (hx : g.walk F x a)
    (ht : T ⊆ F) (hr : ∀ i ∈ T, g.walk F (g.ends i).1 a → i ∈ R)
    (hs : Split.Same (g.face F a) R x y) : g.walk (F \ T) x y := by
  have he : F \ T ∪ T = F := sdiff_union_of_subset ht
  obtain ⟨f,hw⟩ := g.walk_routes (P:=F \ T) (F:=T) (x:=x) (y:=y) (by rwa [he])
  apply g.walk_iff_cut.mpr
  intro l hl
  apply sub_eq_zero.mp
  rw [hw l hl]
  apply sum_eq_zero
  intro i hi
  -- Use the i-th potential normalized at a common root. This also handles removed edges
  -- in a different old component.
  let u := (g.ends i).1
  have reduced (b : V) (hb : g.walk F u b) :
      tag (g.face F b i) x - tag (g.face F b i) y = f i := by
    have hc' : g.closed (F \ T) (tag (g.face F b i)) := by
      intro j h
      exact g.face_closed _ _ _ _ (mem_erase.mpr
        ⟨fun eq => (mem_sdiff.mp h).2 (eq.symm ▸ hi),(mem_sdiff.mp h).1⟩)
    rw [hw _ hc',sum_eq_single_of_mem i hi]
    · rw [(bit_cases _).resolve_left (g.face_jump hf (ht hi) hb),one_mul]
    · intro j hj' hne
      simp only [jump,g.face_closed F b i j (mem_erase.mpr ⟨hne,ht hj'⟩),sub_self,zero_mul]
  have hz : f i = 0 := by
    by_cases ha : g.walk F u a
    · rw [← reduced a ha,sub_eq_zero]
      exact tagged.mpr (hs _ (hr _ hi ha))
    · have h0 : x ∉ g.face F u i :=
        fun h => ha (g.walk_trans (g.walk_symm (g.in_face.mp h).1) hx)
      have h1 : y ∉ g.face F u i :=
        fun h => ha (g.walk_trans (g.walk_symm (g.in_face.mp h).1) (g.walk_trans (g.walk_symm hxy) hx))
      rw [← reduced u (g.walk_self _ _)]
      simp [tag,h0,h1]
  rw [hz,mul_zero]

end
end R67.Net

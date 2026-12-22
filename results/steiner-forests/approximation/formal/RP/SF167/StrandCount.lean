import RP.SF167.TraceSegment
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


theorem edge_marks (hn : U ∈ g.parts Q)
    (hc : g.coversEdges Q B) (he : i ∈ g.partEdges Q Q U) : (B ∩ U).Nonempty := by
  obtain ⟨hi,hu⟩ := mem_filter.mp he
  obtain ⟨⟨x,y⟩,h⟩ := hc i hi
  obtain ⟨hxy,hw,hp⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact ⟨x,(g.in_region hn hx hy hw hp hu).1⟩

theorem strand_line (hf : g.forest Q) (hc : g.coversEdges Q B)
    (hw : W ∈ g.labelsOf Q B) : g.Strait Q B (g.strand Q B W) := by
  refine ⟨g.strand_nonempty hw,?_,g.same_strand _ _ _⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  let U := g.block Q (g.ends i).1
  have hn : U ∈ g.parts Q := g.mem_parts _ _
  have he : i ∈ g.partEdges Q Q U := mem_filter.mpr ⟨hi,rfl⟩
  obtain ⟨a,ha⟩ := g.edge_marks hn hc he
  have hm := g.region_marks hn ha
  have hu := g.in_region_hull hn ha hc he
  obtain ⟨x,y,hx,hy,_,heq⟩ :=
    g.leg hf hm (mem_image_of_mem (g.imprint Q a (B ∩ U)) hu)
  exact ⟨x,y,g.walk_trans (g.walk_symm hx) hy,(g.from_strand hf hc hn ha he).trans heq⟩

def localLabels (Q : Finset E) (B U : Finset V) :=
  (g.partEdges Q Q U).image (g.usersOf Q B)

theorem strand_local (hf : g.forest Q) (hc : g.coversEdges Q B)
    (hn : U ∈ g.parts Q) :
    (g.localLabels Q B U).card ≤ 2*(B ∩ U).card := by
  by_cases he : (g.partEdges Q Q U).Nonempty
  · obtain ⟨i,hi⟩ := he
    obtain ⟨a,ha⟩ := g.edge_marks hn hc hi
    let k := fun W : Finset (V × V) => (B ∩ U).filter fun x => (a,x) ∈ W
    have hk (e) :
        k (g.usersOf Q B e) = g.imprint Q a (B ∩ U) e := by
      ext x
      rw [mem_filter]
      change _ ↔ x ∈ (B ∩ U) ∩ g.face Q a e
      refine Iff.trans ?_ mem_inter.symm
      apply and_congr_right
      intro hx
      have hw := g.region_marks hn ha x hx
      rw [g.users_mem (mem_inter.mp ha).1 (mem_inter.mp hx).1 hw,g.face_path (g.walk_symm hw)]
    refine le_trans (b:=(g.piecesOf Q a (B ∩ U)).card) ?_
      ((g.segments_count (g.region_marks hn ha) ha).trans
        (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)))
    apply card_le_card_of_injOn k
    · intro W hW
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hW
      rw [hk]
      exact mem_image_of_mem _ (g.in_region_hull hn ha hc hj)
    intro W hW X hX h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hW
    obtain ⟨e,he,rfl⟩ := mem_image.mp hX
    rw [hk,hk] at h
    exact g.same_segment_users hf hn ha
      (mem_filter.mpr ⟨g.in_region_hull hn ha hc hj,h⟩)
      (mem_filter.mpr ⟨g.in_region_hull hn ha hc he,rfl⟩)
  unfold localLabels
  rw [not_nonempty_iff_eq_empty.mp he,image_empty,card_empty]
  exact Nat.zero_le _

theorem strand_count (hf : g.forest Q) (hc : g.coversEdges Q B) :
    (g.labelsOf Q B).card ≤ 2*B.card := by
  have h : g.labelsOf Q B ⊆ (g.parts Q).biUnion (g.localLabels Q B) := by
    intro W hW
    obtain ⟨e,he,rfl⟩ := mem_image.mp hW
    exact mem_biUnion.mpr ⟨_,g.mem_parts Q (g.ends e).1,
      mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)⟩
  refine (card_le_card h).trans (card_biUnion_le.trans
    ((sum_le_sum (fun _ hn => g.strand_local hf hc hn)).trans ?_))
  rw [← mul_sum,g.sum_marked]


end
end R67.Net

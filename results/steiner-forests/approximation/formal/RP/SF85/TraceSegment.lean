import RP.SF85.TraceRoad
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}


theorem path_same (hf : g.forest H) (hm : g.marks H a B)
    (hi : i ∈ g.segment H a B U) (hj : j ∈ g.segment H a B U)
    (hx : x ∈ B) (hy : y ∈ B) :
    i ∈ g.path H x y ↔ j ∈ g.path H x y := by
  have h1 := g.hull_origin hm (mem_filter.mp hi).1
  have h2 := g.hull_origin hm (mem_filter.mp hj).1
  have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have ht (u) (hu : u ∈ B) : tag (g.face H a i) u=tag (g.face H a j) u := by
    have hh : u ∈ g.imprint H a B i ↔ u ∈ g.imprint H a B j := by rw [he]
    simp only [imprint,Split.side,mem_inter,hu,true_and] at hh
    simp only [tag,hh]
  have hw := g.walk_trans (g.walk_symm (hm x hx)) (hm y hy)
  rw [g.test_path hf hw (g.face_closed H a i) (g.face_jump hf h1.1 h1.2),
    g.test_path hf hw (g.face_closed H a j) (g.face_jump hf h2.1 h2.2),ht x hx,ht y hy]

theorem in_region (hn : U ∈ g.parts Q) (hx : x ∈ B) (hy : y ∈ B)
    (hw : g.walk Q x y) (he : e ∈ g.path Q x y)
    (hu : g.block Q (g.ends e).1 = U) : x ∈ B ∩ U ∧ y ∈ B ∩ U := by
  have h1 := g.block_eq.mpr (g.path_origin hw he).2
  have h2 := (hu.symm.trans h1)
  exact ⟨mem_inter.mpr ⟨hx,(g.eq_of_in_part hn _).mpr h2⟩,
    mem_inter.mpr ⟨hy,(g.eq_of_in_part hn _).mpr (h2.trans (g.block_eq.mpr hw))⟩⟩

theorem region_marks (hn : U ∈ g.parts Q) (ha : a ∈ B ∩ U) :
    g.marks Q a (B ∩ U) :=
  fun _ hx => g.same_part hn (mem_inter.mp ha).2 (mem_inter.mp hx).2

theorem in_region_hull (hn : U ∈ g.parts Q) (_ha : a ∈ B ∩ U) (hc : g.coversEdges Q B)
    (he : e ∈ g.partEdges Q Q U) : e ∈ g.hull Q a (B ∩ U) := by
  obtain ⟨hi,hu⟩ := mem_filter.mp he
  obtain ⟨⟨x,y⟩,h⟩ := hc e hi
  obtain ⟨hxy,hw,hp⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hx',hy'⟩ := g.in_region hn hx hy hw hp hu
  rcases mem_union.mp (g.path_triangle Q x a y hp) with h1|h1
  · rw [g.path_symm] at h1
    exact mem_biUnion.mpr ⟨x,hx',h1⟩
  exact mem_biUnion.mpr ⟨y,hy',h1⟩

theorem same_segment_users (hf : g.forest Q) (hn : U ∈ g.parts Q) (ha : a ∈ B ∩ U)
    (hi : i ∈ g.segment Q a (B ∩ U) S) (hj : j ∈ g.segment Q a (B ∩ U) S) :
    g.usersOf Q B i=g.usersOf Q B j := by
  have hm := g.region_marks hn ha
  have he (i) (hi : i ∈ g.segment Q a (B ∩ U) S) : g.block Q (g.ends i).1=U :=
    (g.block_eq.mpr (g.hull_origin hm (mem_filter.mp hi).1).2).trans
      ((g.eq_of_in_part hn _).mp (mem_inter.mp ha).2).symm
  ext ⟨x,y⟩
  simp only [usersOf,mem_filter,mem_product]
  apply and_congr_right
  rintro ⟨hx,hy⟩
  apply and_congr_right
  intro hw
  constructor
  · intro h
    obtain ⟨hx',hy'⟩ := g.in_region hn hx hy hw h (he _ hi)
    exact (g.path_same hf hm hi hj hx' hy').mp h
  intro h
  obtain ⟨hx',hy'⟩ := g.in_region hn hx hy hw h (he _ hj)
  exact (g.path_same hf hm hi hj hx' hy').mpr h

theorem users_imprint (hn : U ∈ g.parts Q) (ha : a ∈ B ∩ U)
    (he : g.usersOf Q B i=g.usersOf Q B j) :
    g.imprint Q a (B ∩ U) i=g.imprint Q a (B ∩ U) j := by
  ext x
  simp only [imprint,Split.side,mem_inter]
  apply and_congr_right
  intro h
  have hw := g.same_part hn (mem_inter.mp ha).2 h.2
  have h1 := g.users_mem (i:=i) (mem_inter.mp ha).1 h.1 hw
  rw [g.face_path (g.walk_symm hw),g.face_path (g.walk_symm hw),← h1,he,
    g.users_mem (mem_inter.mp ha).1 h.1 hw]

theorem from_strand (hf : g.forest Q) (hc : g.coversEdges Q B)
    (hn : U ∈ g.parts Q) (ha : a ∈ B ∩ U)
    (hi : i ∈ g.partEdges Q Q U) :
    g.strand Q B (g.usersOf Q B i) =
      g.segment Q a (B ∩ U) (g.imprint Q a (B ∩ U) i) := by
  have hm := g.region_marks hn ha
  have h0 := g.in_region_hull hn ha hc hi
  ext j
  constructor
  · intro hj
    have he := g.users_imprint hn ha (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨(g.mem_hull hm).mpr (he.symm ▸ g.touched_hull hm h0),he⟩
  intro hj
  exact mem_filter.mpr ⟨g.segment_sub _ _ _ _ hj,g.same_segment_users hf hn ha hj
    (mem_filter.mpr ⟨h0,rfl⟩)⟩


end
end R85.Net


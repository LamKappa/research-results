import RP.SF167.Branches
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

def hull (F : Finset E) (a : V) (B : Finset V) := B.biUnion (g.path F a)
def imprint (F : Finset E) (a : V) (B : Finset V) := Split.side (g.face F a) B
def piecesOf (F : Finset E) (a : V) (B : Finset V) :=
  (g.hull F a B).image (g.imprint F a B)
def segment (F : Finset E) (a : V) (B U : Finset V) :=
  (g.hull F a B).filter fun i => g.imprint F a B i=U
def marks (F : Finset E) (a : V) (B : Finset V) := ∀ x ∈ B, g.walk F a x

omit [DecidableEq V] [Fintype V] in
theorem hull_sub (F : Finset E) (a : V) (B : Finset V) : g.hull F a B ⊆ F := by
  intro i hi
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hi
  exact g.path_sub _ _ _ hx
omit [DecidableEq V] [Fintype V] in
theorem hull_origin (hm : g.marks F a B) (he : i ∈ g.hull F a B) : g.branch F a i := by
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp he
  exact g.path_origin (hm x hx) hi

theorem touched_hull (hm : g.marks F a B) (hi : i ∈ g.hull F a B) :
    (g.imprint F a B i).Nonempty := by
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp hi
  exact ⟨x,mem_inter.mpr ⟨hx,(g.face_path (g.walk_symm (hm x hx))).mpr he⟩⟩

theorem mem_hull (hm : g.marks F a B) : i ∈ g.hull F a B ↔
    (g.imprint F a B i).Nonempty := by
  refine ⟨g.touched_hull hm,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨hb,hc⟩ := mem_inter.mp hx
  exact mem_biUnion.mpr ⟨x,hb,(g.face_path (g.walk_symm (hm _ hb))).mp hc⟩

theorem segments_count (hm : g.marks F a B) (ha : a ∈ B) :
    (g.piecesOf F a B).card ≤ 2*(B.card-1) := by
  let S := g.hull F a B
  obtain ⟨R,hr⟩ := Split.trace_exists (g.face F a) S B
  have he : S.image (g.imprint F a B) = R.image (g.imprint F a B) := by
    apply Subset.antisymm _ (image_mono _ hr.sub)
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr (hr.covers j hj)
  have ho := hr.sub.trans (g.hull_sub F a B)
  change (S.image _).card ≤ _
  rw [he]
  exact card_image_le.trans (Split.plain_count ((g.face_nested F a).sub ho) ha
    (fun i _ => g.not_face F a i) (fun _ h => g.touched_hull hm (hr.sub h)) hr.unique)

theorem common_face (hm : g.marks F a B)
    (hi : i ∈ g.segment F a B U) (hj : j ∈ g.segment F a B U) :
    g.face F a i ⊆ g.face F a j ∨ g.face F a j ⊆ g.face F a i := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  obtain ⟨h3,h4⟩ := mem_filter.mp hj
  obtain ⟨x,hx⟩ := g.touched_hull hm h1
  have hv : x ∈ g.imprint F a B j := by rwa [h4,← h2]
  obtain ⟨hb,hx'⟩ := mem_inter.mp hx
  have hw := hm x hb
  exact g.face_chain F a x i j ((g.face_path (g.walk_symm hw)).mp hx')
    ((g.face_path (g.walk_symm hw)).mp (mem_inter.mp hv).2) hw

theorem segment_sub (F : Finset E) (a : V) (B U : Finset V) : g.segment F a B U ⊆ F :=
  (filter_subset _ _).trans (g.hull_sub _ _ _)

theorem segment_convex (hm : g.marks F a B) (hi : i ∈ g.segment F a B U)
    (hj : j ∈ g.segment F a B U) (he : g.face F a i ⊆ g.face F a e)
    (he' : g.face F a e ⊆ g.face F a j) : e ∈ g.segment F a B U := by
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hs : g.imprint F a B i ⊆ g.imprint F a B e :=
    inter_subset_inter (Subset.refl _) he
  have ht : g.imprint F a B e ⊆ g.imprint F a B j :=
    inter_subset_inter (Subset.refl _) he'
  exact mem_filter.mpr ⟨(g.mem_hull hm).mpr
    ((g.touched_hull hm (mem_filter.mp hi).1).mono hs),Subset.antisymm
      (ht.trans hj'.subset) (hi'.symm.subset.trans hs)⟩

end
end R67.Net

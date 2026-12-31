import RP.SF167.RoadUnion
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

variable {g} {R D₀ : ℚ}

omit [Fintype V] in
theorem Posts.restrict_one (st : g.Posts F X) (hf : g.forest F)
    (hs : G ⊆ F) (hc : g.coversEdges G X)
    (r : g.RunIn G (X ∪ st.ends) K a b)
    (hi : i ∈ K) : g.RunIn F X K a b := by
  let W := g.usersOf F X i
  have hw : W ∈ g.labelsOf F X := mem_image_of_mem _ (hs (r.sub hi))
  have hm : i ∈ g.strand F X W := mem_filter.mpr ⟨hs (r.sub hi),rfl⟩
  obtain ⟨u,hu,v,hv,huv,h⟩ := g.user_exists hc (r.sub hi)
  have hsub : g.path F (st.head W) (st.tail W) ⊆ G := by
    rw [← st.line W hw]
    intro j hj
    apply g.path_sub G u v
    rw [g.sub_path_eq hf huv hs]
    exact g.same_strand _ _ _ _ hu _ hv (g.lift_walk huv hs) _ hm _ hj
      ((g.sub_path_eq hf huv hs).subset h)
  have hp := g.lift_walk (g.path_walk hf (st.ready _ hw)) hsub
  have he := (g.sub_path_eq hf hp hs).trans (st.line _ hw).symm
  have hks : K ⊆ g.strand F X W := by
    intro j hj
    exact he.subset (r.same _ (mem_union_right _ (st.start_stop hw).1)
      _ (mem_union_right _ (st.start_stop hw).2) hp _ hi _ hj (he.symm.subset hm))
  exact ⟨g.lift_walk r.walk hs,r.path.trans (g.sub_path_eq hf r.walk hs),
    fun _ hx _ hy hxy _ hi' _ hj' =>
      g.same_strand _ _ _ _ hx _ hy hxy _ (hks hi') _ (hks hj')⟩

theorem Guard.trim [Nonempty V] (h : g.Guard F X D₀ R)
    (hface : g.Faces F X U D₀) (hs : G ⊆ F) (hc : g.coversEdges G X) :
    ∃ Y, X ⊆ Y ∧ Y.card ≤ 5*X.card ∧ g.Guard G Y D₀ R ∧ g.Faces G Y U D₀ := by
  obtain ⟨st⟩ := g.posts_exist h.forest h.seen
  have lift {K : Finset E} {a b x : V} (hr : g.RunIn G (X ∪ st.ends) K a b)
      (hx : x ∈ g.vertices K) : g.RunIn F X K a b := by
    obtain ⟨_,hi,_⟩ := g.mem_vertices.mp hx
    exact st.restrict_one h.forest hs hc hr hi
  refine ⟨X ∪ st.ends,subset_union_left,?_,
    ⟨g.forest_sub h.forest hs,g.cover_more hc subset_union_left,?_,?_⟩,?_⟩
  · have := st.size;have := g.strand_count h.forest h.seen
    have := card_union_le X st.ends
    omega
  · exact fun _ _ _ hr _ hx => h.short _ _ _ (lift hr hx) _ hx
  · exact fun _ _ _ hr _ _ _ hy hd _ hx _ hy' =>
      h.apart _ _ _ (lift hr hx) _ _ _ (lift hy hy') hd _ hx _ hy'
  exact fun _ _ _ hr _ hx => hface _ _ _ (lift hr hx) _ hx

omit [Fintype V] in
theorem Faces.more (h : g.Faces F X U D₀) (hs : X ⊆ A) :
    g.Faces F A U D₀ := fun _ _ _ hr => h _ _ _ (hr.narrow hs)

omit [Fintype V] in
theorem guard_zero (g : Net V E D) (X : Finset V) (D₀ R : ℚ) :
    g.Guard ∅ X D₀ R := by
  have hv {K} {a b x} (h : g.RunIn ∅ X K a b) (hx : x ∈ g.vertices K) : False := by
    obtain ⟨_,he,_⟩ := g.mem_vertices.mp hx
    exact notMem_empty _ (h.sub he)
  exact ⟨by simp [forest],by simp [coversEdges],fun _ _ _ hr _ hx => (hv hr hx).elim,
    fun _ _ _ hr _ _ _ _ _ _ hx => (hv hr hx).elim⟩

end
end R67.Net

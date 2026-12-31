import RP.SF167.WireCharge
import RP.SF167.MixedTravel
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
open Parcel
namespace Posts
variable (st : g.Posts F X)


def endsOf (W : Finset (V × V)) := (st.head W,st.tail W)

def whole (g : Net V E D) (F : Finset E) (X : Finset V) (H : Finset E) :=
  (g.labelsOf F X).filter fun W => g.strand F X W ⊆ H

def jobs (H : Finset E) := (whole g F X H).image st.endsOf

omit [Fintype V] [Fintype E] in
theorem whole_mono (h : H ⊆ G) : whole g F X H ⊆ whole g F X G :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2.trans h)⟩

omit [Fintype V] [Fintype E] in
theorem jobs_mono (h : H ⊆ G) : st.jobs H ⊆ st.jobs G :=
  image_mono _ (whole_mono h)

omit [Fintype V] in
theorem jobs_supply (H : Finset E) : Supplied g univ (st.jobs H) := by
  rintro _ he
  obtain ⟨W,hW,rfl⟩ := mem_image.mp he
  exact g.lift_walk (st.ready _ (mem_filter.mp hW).1) (subset_univ _)

omit [Fintype E] in
theorem jobs_count (hf : g.forest F) (hc : g.coversEdges F X) (H : Finset E) :
    (st.jobs H).card ≤ 2*X.card :=
  card_image_le.trans ((card_le_card (filter_subset _ _)).trans (g.strand_count hf hc))

omit [Fintype V] [Fintype E] in
theorem whole_path (hx : x ∈ X) (hy : y ∈ X) (hw : g.walk F x y) :
    (whole g F X (g.path F x y)).biUnion (g.strand F X)=g.path F x y := by
  refine Subset.antisymm (biUnion_subset.mpr (fun _ h => (mem_filter.mp h).2)) ?_
  intro i hi
  have he := g.path_sub _ _ _ hi
  have h : i ∈ g.strand F X (g.usersOf F X i) := mem_filter.mpr ⟨he,rfl⟩
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ he,
    fun _ hj => g.same_strand _ _ _ _ hx _ hy hw _ h _ hj hi⟩,h⟩

omit [Fintype V] [Fintype E] in
theorem whole_sep (U : Finset (Finset (V × V))) :
    (↑U : Set (Finset (V × V))).PairwiseDisjoint (g.strand F X) :=
  fun _ _ _ _ hn => g.separate_strands _ _ hn

omit [Fintype V] [Fintype E] in
theorem travels (hf : g.forest F) (hx : x ∈ X) (hy : y ∈ X) (hw : g.walk F x y) :
    g.jobGraph.walk (st.jobs (g.path F x y)) x y := by
  apply g.jobGraph.walk_iff_cut.mpr
  intro l hl
  apply sub_eq_zero.mp
  have h : ∑ i ∈ g.path F x y,g.jump l i = 0 := by
    rw [←whole_path hx hy hw, sum_biUnion (whole_sep _)]
    apply sum_eq_zero
    intro W hW
    have hn := (mem_filter.mp hW).1
    rw [st.line _ hn,←g.path_formula hf (st.ready _ hn)]
    exact sub_eq_zero.mpr (hl (st.endsOf W) (mem_image_of_mem _ hW))
  exact (g.path_formula hf hw l).trans h

omit [Fintype V] [Fintype E] in
theorem all_jobs (hf : g.forest F) (hx : x ∈ X) (hy : y ∈ X) (hw : g.walk H x y)
    (hs : H ⊆ F) : g.jobGraph.walk (st.jobs H) x y :=
  g.jobGraph.lift_walk (st.travels hf hx hy (g.lift_walk hw hs))
    (st.jobs_mono (g.path_min hw hs))

end Posts

end
end R67.Net

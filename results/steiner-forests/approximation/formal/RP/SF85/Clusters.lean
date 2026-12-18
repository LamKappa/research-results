import RP.SF85.Meter
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} {R D₀ t₀ : ℚ} {st : g.Posts F X}


namespace Posts
variable (st : g.Posts F X)

def central (t c : ℚ) (z : V) :=
  F.filter fun i => ∃ x, g.edgeEnd i x ∧ g.within x z c ∧
     ¬g.onRim x (st.head (g.usersOf F X i)) (st.tail (g.usersOf F X i)) t

def fringe (t : ℚ) (W : Finset (V × V)) :=
  (g.strand F X W).filter fun i => ∃ x,g.edgeEnd i x ∧ g.onRim x (st.head W) (st.tail W) t

theorem meetings (hg : g.Guard F X D₀ R) (hR : 2*c ≤ R)
    (hi : i ∈ st.central (D₀*(2*c)) c z) (hj : j ∈ st.central (D₀*(2*c)) c z) :
    g.usersOf F X i=g.usersOf F X j := by
  obtain ⟨hi,x,hx,h1,hx'⟩ := mem_filter.mp hi
  obtain ⟨hj,y,hy,h2,hy'⟩ := mem_filter.mp hj
  have h3 := st.runIn (show g.usersOf F X i ∈ g.labelsOf F X from mem_image_of_mem _ hi)
  have h4 := st.runIn (show g.usersOf F X j ∈ g.labelsOf F X from mem_image_of_mem _ hj)
  by_contra hn
  exact (hg.apart _ _ _ h3 _ _ _ h4 (g.separate_strands _ _ hn)
    x (g.mem_vertices.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,hx⟩)
    y (g.mem_vertices.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩,hy⟩)
    _ hR ((h1.trans h2.symm).mono (two_mul c).symm.le)).elim hx' hy'

theorem center_cost (hg : g.Guard F X D₀ R) (hD : 0 ≤ D₀)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hR : 2*c ≤ R) (z : V) :
    (g.meter d hd).bill (st.central (D₀*(2*c)) c z) ≤ D₀*(2*c)+2*d := by
  rcases (st.central (D₀*(2*c)) c z).eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,bill_empty]; positivity
  have hr := st.runIn (show g.usersOf F X i ∈ g.labelsOf F X from
    mem_image_of_mem _ (mem_filter.mp hi).1)
  apply hg.segment_bill hr hD hd hc z (fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,st.meetings hg hR h hi⟩)
  intro j hj
  obtain ⟨_,x,hx,h,_⟩ := mem_filter.mp hj
  exact ⟨x,hx,h⟩

theorem fringe_cost (hg : g.Guard F X D₀ R) (hD : 0 ≤ D₀)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (h : W₁ ∈ g.labelsOf F X) :
    (g.meter d hd).bill (st.fringe t W₁) ≤ 2*(D₀*(2*t)+2*d) := by
  let f (x : V) := (g.strand F X W₁).filter fun i =>
    ∃ y,g.edgeEnd i y ∧ g.within y x t
  have hs : st.fringe t W₁ ⊆ f (st.head W₁) ∪ f (st.tail W₁) := by
    intro i hi
    obtain ⟨hi,x,hx,hh⟩ := mem_filter.mp hi
    exact mem_union.mpr (hh.imp (fun h => mem_filter.mpr ⟨hi,x,hx,h⟩)
      (fun h => mem_filter.mpr ⟨hi,x,hx,h⟩))
  have hf (x : V) : (g.meter d hd).bill (f x) ≤ D₀*(2*t)+2*d :=
    hg.segment_bill (st.runIn h) hD hd ht x (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  rw [two_mul]
  exact ((g.meter d hd).bill_mono hs).trans
    (((g.meter d hd).union_le _ _).trans (add_le_add (hf _) (hf _)))

end Posts

end
end R85.Net


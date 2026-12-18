import RP.SF85.Clusters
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

theorem field_split (U : Finset V) (c t : ℚ) :
    F.filter (g.visibleSide U c) ⊆
      (g.labelsOf F X).biUnion (st.fringe t) ∪ U.biUnion (st.central t c) := by
  intro i hi
  obtain ⟨hi,x,hx,z,hz,hw⟩ := mem_filter.mp hi
  by_cases h : g.onRim x (st.head (g.usersOf F X i)) (st.tail (g.usersOf F X i)) t
  · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_image_of_mem (g.usersOf F X) hi,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,x,hx,h⟩⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,hz,mem_filter.mpr ⟨hi,x,hx,hw,h⟩⟩)

def centers := X ∪ st.ends

theorem centers_size (hg : g.Guard F X D₀ R) : st.centers.card ≤ 5*X.card := by
  have h := (card_union_le X st.ends).trans (Nat.add_le_add le_rfl st.size)
  have := g.strand_count hg.forest hg.seen
  unfold centers
  omega

theorem many_balls (hg : g.Guard F X D₀ R) (hD : 1 ≤ D₀)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hR : 2*c ≤ R) :
    g.sightBill F st.centers c d ≤ (X.card:ℚ) * (40*D₀^2*c + 20*d) := by
  let C := D₀*(2*c)
  let w := g.meter d hd
  have h₀ := zero_le_one.trans hD
  have hC : 0 ≤ C := by unfold C;positivity
  have hf (W) (h : W ∈ g.labelsOf F X) := st.fringe_cost hg h₀ hd hC h
  have hz := st.center_cost hg h₀ hd hc hR
  have h1 := (w.bill_family _ _).trans (sum_le_sum hf)
  have h2 := (w.bill_family st.centers _).trans (sum_le_sum fun z _ => hz z)
  rw [sum_const,nsmul_eq_mul] at h1 h2
  have h3 : ((g.labelsOf F X).card:ℚ) ≤ 2*(X.card:ℚ) := by
    exact_mod_cast g.strand_count hg.forest hg.seen
  have h4 : (st.centers.card:ℚ) ≤ 5*(X.card:ℚ) := by exact_mod_cast st.centers_size hg
  have h5 := (w.bill_mono (st.field_split st.centers c C)).trans (w.union_le ..)
  refine (h5.trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
    (h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity))))).trans ?_
  have h6 : D₀*c ≤ D₀^2*c :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hD]) hc
  unfold C
  have hx : 0 ≤ (X.card:ℚ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left h6 hx,mul_nonneg hx hd,
    mul_nonneg hx (mul_nonneg (sq_nonneg D₀) hc)]

theorem single_ball (hg : g.Guard F X D₀ R) (hD : 0 ≤ D₀)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hR : 2*c ≤ R)
    (hz : ¬g.nearby st.centers z (c+D₀*(2*c))) :
    g.sightBill F {z} c d ≤ D₀*(2*c)+2*d := by
  apply le_trans _ (st.center_cost hg hD hd hc hR z)
  apply (g.meter d hd).bill_mono
  intro i hi
  obtain ⟨hi,x,hx,v,hv,hw⟩ := mem_filter.mp hi
  rw [mem_singleton.mp hv] at hw
  refine mem_filter.mpr ⟨hi,x,hx,hw,?_⟩
  have ht := st.start_stop (show g.usersOf F X i ∈ g.labelsOf F X from mem_image_of_mem _ hi)
  rintro (he|he)
  · exact hz ⟨_,mem_union_right _ ht.1,hw.symm.trans he⟩
  exact hz ⟨_,mem_union_right _ ht.2,hw.symm.trans he⟩
end Posts

end
end R85.Net


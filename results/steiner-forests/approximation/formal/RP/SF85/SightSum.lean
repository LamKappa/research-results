import RP.SF85.SightCap
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}

variable {ids : Finset ι} {J₁ J₂ : Finset ι} {f : ι → Pouch D}
    {bands black : Finset ℚ} {C₀ T₀ : ℚ} {A₁ : Finset D} {ν : ι → E → ℚ}


variable {g}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq ι] in
theorem by_bin_here (Z : Finset ι) (y b₀ : ι → ℚ) (f : ι → Pouch D)
    (g : Net V E D) (U : Finset V) (t c u : ℚ) :
    g.labelsHere f (binAt b₀ Z u) y b₀ t U c =
      ∑ i ∈ binAt b₀ (g.here f Z b₀ t U c) u,y i := by
  unfold labelsHere
  apply sum_congr _ fun _ _ => rfl
  ext i
  simp only [here,mem_filter,bin_iff]
  tauto

omit [Fintype V] [DecidableEq ι] in
theorem low_caps (h₁ : 0 ≤ κ)
    (hs : SideScale Z y b₀ levels γ)
    (h : ∀ t ∈ levels,g.Fits (q t) (binAt (twice b₀) (tips Z) t) (g.endsAt f) (twice y) κ)
    (c t : ℚ) (U : Finset V) :
    let L := levels.filter (· ≤ t)
    g.bill ((L.biUnion fun u => (q u).body).filter (g.visibleSide U c)) ≤
      2*packSize*κ*g.labelsHere f Z y b₀ t U (c+κ*t) := by
  intro L
  let I := g.here f Z b₀ t U (c+κ*t)
  have hsub : (L.biUnion fun u => (q u).body).filter (g.visibleSide U c) ⊆
      L.biUnion fun u => (q u).body.filter (g.visibleSide U c) := by
    intro e he
    obtain ⟨he,hc⟩ := mem_filter.mp he
    obtain ⟨u,hu,h'⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨h',hc⟩⟩
  have ht (u) (hu : u ∈ L) :
      g.bill ((q u).body.filter (g.visibleSide U c)) ≤ 2*packSize*κ*∑ i ∈ binAt b₀ I u,y i := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    have hg := h u h1
    rw [tips_bin] at hg
    have hb : ∀ i ∈ binAt b₀ Z u,b₀ i ≤ t :=
      fun _ h => (bin_iff.mp h).2.le.trans h2
    unfold I
    rw [←by_bin_here]
    exact hg.local_cost hb (fun _ hi => hs.covers _ (bin_iff.mp hi).1) h₁
  have hI : ∀ i ∈ I,b₀ i ∈ L := fun i hi => mem_filter.mpr
    ⟨hs.place _ (mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  have he : (∑ u ∈ L,∑ i ∈ binAt b₀ I u,y i) = ∑ i ∈ I,y i :=
    sum_fiberwise_of_maps_to hI y
  refine (g.bill_mono hsub).trans ((g.bill_family _ _).trans ((sum_le_sum ht).trans_eq ?_))
  rw [←mul_sum,he]
  rfl

omit [Fintype V] [DecidableEq ι] in
theorem sight_layer (h₁ : 0 ≤ κ)
    (hs : SideScale Z y b₀ levels γ)
    (h : ∀ t ∈ levels,g.Fits (q t) (binAt (twice b₀) (tips Z) t) (g.endsAt f) (twice y) κ)
    (ht : 0 ≤ d) :
    g.sightBill (raw root levels q) U c d ≤
      g.sightBill (raw root (aboveAt levels t) q) U c d +
        2*packSize*κ*g.labelsHere f Z y b₀ t U (c+κ*t) := by
  refine (sight_split ?_ ht).trans (add_le_add le_rfl (low_caps h₁ hs h c t U))
  intro e he
  rcases mem_raw.mp he with h|⟨u,hu,h⟩
  · exact mem_union_left _ (mem_raw.mpr (.inl h))
  rcases le_or_gt u t with hl|hl
  · exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,hl⟩,h⟩)
  exact mem_union_left _ (mem_raw.mpr (.inr ⟨u,mem_filter.mpr ⟨hu,hl⟩,h⟩))

end
end R85.Net


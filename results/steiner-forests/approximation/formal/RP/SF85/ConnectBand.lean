import RP.SF85.ReachNext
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

variable {g} {q q' : Patch V E}
namespace Deployment
variable (a₀ : Deployment g Z r U (fun i => κ*y i) D₀ R)


omit [DecidableEq ι] in
theorem to_previous (he : a₀.endsAt s X ρ)
    (h₁ : 0 ≤ κ) (h₂ : 0 ≤ ρ) (hs : ∀ i ∈ Z,y i ≤ t)
    (hx : x ∈ g.sites a₀.frame (Z.image r)) :
    ∃ v ∈ X,v ∈ (a₀.patch s).marks ∧
     g.tripVia a₀.frame (insert x (a₀.patch s).marks) (a₀.patch s).legs x v ((κ+ρ)*t) := by
  obtain ⟨i,hi,hx'⟩ := a₀.nearby_turn hx
  let Y := insert x (a₀.patch s).marks
  let W := (a₀.patch s).legs
  have ht : a₀.bend i ∈ Y := mem_insert_of_mem (a₀.marked _ (a₀.turns _ hi))
  have h₀ := g.raw_trip (mem_insert_self x (a₀.patch s).marks) ht hx' W
  have hm : (a₀.bend i,a₀.stop i) ∈ W := mem_union_left _ (mem_image_of_mem _ hi)
  have hw : (a₀.stop i,s i) ∈ W := mem_union_right _ (mem_image_of_mem _ hi)
  have h := (h₀.trans (g.bought_trip hm _ _)).trans (g.bought_trip hw _ _)
  refine ⟨s i,(he _ hi).1,mem_union_right _ (mem_image_of_mem _ hi),
    h.more (Subset.refl _) (Subset.refl _) (Subset.refl _) ?_⟩
  rw [sub_add_cancel,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hs _ hi) h₁)
    ((g.metric_le (he _ hi).2).trans (mul_le_mul_of_nonneg_left (hs _ hi) h₂))

theorem connected (he : a₀.endsAt s (X ∪ g.vertices q.body) ρ)
    (h₁ : 0 ≤ κ) (h₂ : 0 ≤ ρ) (ht : 0 ≤ t) (hs : ∀ i ∈ Z,y i ≤ t)
    (h' : g.linkedUp q Z₁ r X c) (hc : 0 ≤ c) :
    g.linkedUp (q.join (a₀.patch s)) (Z₁ ∪ Z) r X ((κ+ρ)*t+c) := by
  intro x hx
  have hd : x ∈ g.sites q.body (Z₁.image r) ∨ x ∈ g.sites a₀.frame (Z.image r) := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,he,h⟩ := g.mem_vertices.mp h
      exact (mem_union.mp he).imp
        (fun h1 => mem_union_left _ (g.mem_vertices.mpr ⟨e,h1,h⟩))
        (fun h1 => mem_union_left _ (g.mem_vertices.mpr ⟨e,h1,h⟩))
    rw [image_union] at h
    exact (mem_union.mp h).imp (mem_union_right _) (mem_union_right _)
  rcases hd with h|h
  · exact (h' _ h).more subset_union_left subset_union_left subset_union_left
      (Subset.refl _) (le_add_of_nonneg_left (mul_nonneg (add_nonneg h₁ h₂) ht))
  obtain ⟨v,hv,hk,hm⟩ := a₀.to_previous he h₁ h₂ hs h
  exact (hm.more subset_union_right (insert_subset_insert _ subset_union_right)
    subset_union_right le_rfl).stop (mem_union_right _ hk)
      ((mem_union.mp hv).imp_right fun ha => (h' _ (mem_union_left _ ha)).more
        subset_union_left subset_union_left subset_union_left (Subset.refl _) le_rfl) hc

end Deployment

end
end R85.Net


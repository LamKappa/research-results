import RP.SF85.RateTower
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open Parcel

variable {lamp : Gauge} {h : g.Posts K A} {β β₀ : ℚ}

variable {γ : ℚ} {levels L₁ L₂ : Finset ℚ} {Q₀ : Rack V E} {X₀ : Finset V} {root : Finset E}
    {mapQ : ℚ → V → V → ℚ} {pr : V × V → ℚ} {T₀ : ℚ} {A₁ : Finset D} 


namespace Tower
variable (P₀ : g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ)
include P₀


theorem budget (_ht : t ∈ levels) :
    88*packSize*lamp.error*before levels t*((binAt b₀ Z t).card:ℚ)
      ≤ prec*∑ i ∈ binAt b₀ Z t,y₀ i := by
  rw [mul_comm (88*packSize*lamp.error*_),←nsmul_eq_mul,←sum_const,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨h₁,he⟩ := bin_iff.mp hi
  have h0 := lamp.error_pos
  have hw := pack_pos
  have h2 : before levels t ≤ γ*y₀ i := he ▸ P₀.scale.left h₁
  exact (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 88*packSize*lamp.error by positivity)).trans
    (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right P₀.spare (P₀.scale.positive _ h₁).le)

theorem telescope (ht : t ∈ levels) (hx : X.card ≤ 5*A.card+44*((binAt b₀ Z t).card*Sweep.width)) :
    2*lamp.error*before levels t*X.card+lamp.error*t*A.card ≤
      2*lamp.error*t*A.card + prec*∑ i ∈ binAt b₀ Z t,y₀ i := by
  have h0 := before_nn levels t
  have h1 := lamp.error_pos
  have hx' : (X.card:ℚ) ≤ 5*(A.card:ℚ)+44*(((binAt b₀ Z t).card:ℚ)*packSize) := by unfold packSize;exact_mod_cast hx
  have h2 := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*lamp.error*before levels t by positivity)
  have h3 := mul_le_mul_of_nonneg_right (P₀.space t ht)
    (show 0 ≤ lamp.error*(A.card:ℚ) by positivity)
  linarith only [P₀.budget ht,h2,h3]

omit P₀ in
omit [Fintype V] [Fintype E] in
theorem smaller_prev (ht : t ∈ levels) (hK : g.Stack root X₀ levels Q₀ D₀ R₀)
    (hA : postsAt X₀ (aboveAt levels t) Q₀ ⊆ A) :
    g.Guard (raw root (aboveAt levels t) Q₀) A D₀ R₀ ∧
    Disjoint (raw root (aboveAt levels t) Q₀) (Q₀ t).body ∧
    raw root (atLeast levels t) Q₀ = raw root (aboveAt levels t) Q₀ ∪ (Q₀ t).body ∧
    g.highSites root X₀ levels Q₀ t ⊆ g.sites (raw root (aboveAt levels t) Q₀) A := by
  have hs : aboveAt levels t ⊆ levels.erase t := fun _ hi =>
    mem_erase.mpr ⟨(mem_filter.mp hi).2.ne',(mem_filter.mp hi).1⟩
  have he : atLeast levels t = insert t (aboveAt levels t) := by
    ext u; simp only [aboveAt,atLeast,mem_filter,mem_insert]; grind
  exact ⟨(hK.control _ (filter_subset _ _)).more hA,
    (hK.free t ht).symm.mono_left (raw_mono hs),by rw [he,take_band (by simp [aboveAt])],
    union_subset_union (Subset.refl _) (subset_union_left.trans hA)⟩

omit P₀ in
omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem add_marks (_ht : t ∈ levels)
    (hA : postsAt X₀ (aboveAt levels t) Q₀ ⊆ A) (B : Finset V) :
    postsAt X₀ (atLeast levels t) Q₀ ⊆ A ∪ B ∪ (Q₀ t).marks := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (mem_union_left _ (hA (mem_union_left _ hx)))
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hx
  obtain ⟨hi,h₁⟩ := mem_filter.mp hu
  rcases h₁.eq_or_lt with he|he
  · exact mem_union_right _ (he.symm ▸ h)
  exact mem_union_left _ (mem_union_left _ (hA (mem_union_right _
    (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hi,he⟩,h⟩))))

end Tower

end
end R85.Net


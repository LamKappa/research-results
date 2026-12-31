import RP.SF167.CampaignFinish
namespace R67.Net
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

variable {g} [DecidableEq D] {x₀ : Net.Source g f A₁ ids y M₀ T₀}

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


omit [Fintype V] [Fintype E] in
theorem unbought (hz₀ : Z ⊆ ids) (h : a₀.stops J₁ Z Z₁ H)
    (hfree : ∑ i ∈ ids \ (J₁ ∪ Z),y i ≤ 2*prec*T₀) :
    ∑ i ∈ ids \ (J₁ ∪ Z₁),observed (a₀.mass (J₁ ∪ Z₁)) H i ≤ 4*prec*T₀ := by
  let I := ids \ (J₁ ∪ Z₁)
  let L := ids \ (J₁ ∪ Z)
  let C := a₀.active (J₁ ∪ Z₁) H (Z \ Z₁)
  have hm (i) (hi : i ∈ I) :
      observed (a₀.mass (J₁ ∪ Z₁)) H i ≤ (if i ∈ L then y i else 0) +
        (if i ∈ C then y i else prec*y i) := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hy := (a₀.positive _ hi).le
    have h1 : 0 ≤ prec*y i := mul_nonneg prec_pos.le hy
    have h2 := a₀.allowance (J₁ ∪ Z₁) i hi H
    by_cases hL : i ∈ L
    · rw [ite_eq_left hL]
      exact h2.trans (le_add_of_nonneg_right (by split <;> assumption))
    rw [ite_eq_right hL,zero_add]
    split
    · exact h2
    next hc =>
      have hz : i ∈ Z := by
        by_contra h
        exact hL (mem_sdiff.mpr ⟨hi,fun h' =>
          (mem_union.mp h').elim (fun hh => hn (mem_union_left _ hh)) h⟩)
      exact le_of_not_ge fun h => hc (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hz,fun hx => hn (mem_union_right _ hx)⟩,h⟩)
  have hf : (∑ i ∈ I.filter (· ∈ L),y i) ≤ 2*prec*T₀ :=
    (sum_le_sum_of_subset_of_nonneg (show I.filter (· ∈ L) ⊆ L from fun _ h => (mem_filter.mp h).2)
      (fun _ hi _ => (a₀.positive _ (mem_sdiff.mp hi).1).le)).trans hfree
  have hL : (∑ i ∈ I.filter (· ∈ C),y i) ≤ prec*T₀ := by
    have hm : ∀ i ∈ C,0 ≤ y i := by
      intro i hi
      have hi' := (mem_sdiff.mp (mem_filter.mp hi).1).1
      exact (a₀.positive _ (hz₀ hi')).le
    exact (sum_le_sum_of_subset_of_nonneg (show I.filter (· ∈ C) ⊆ C from fun _ h =>
      (mem_filter.mp h).2) (fun _ hi _ => hm _ hi)).trans h
  have hpass : ∑ i ∈ I.filter (· ∉ C),prec*y i ≤ prec*T₀ := by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (a₀.sum_le ((filter_subset _ _).trans sdiff_subset)) prec_pos.le
  have hu := sum_le_sum hm
  rw [sum_add_distrib,←sum_filter,sum_ite] at hu
  linarith only [hu,hf,hL,hpass]

end Source

end
end R67.Net

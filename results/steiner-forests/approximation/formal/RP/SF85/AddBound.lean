import RP.SF85.Fabric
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


variable {g}
def Phasing (g : Net V E D) (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (q : Rack V E) (Z₁ Z₂ : Finset ι) (r : ι → V) (y b₀ : ι → ℚ)
    (D₀ R κ ρ : ℚ) (r₀ : ℕ) (seen : Finset ℚ) :=
  g.Fabric root X₀ levels q (included Z₁ Z₂ b₀ seen) r y b₀ D₀ R κ
    (distancePay κ ρ r₀ seen) (headroom κ r₀ levels seen)

namespace Phasing
variable (a₀ : g.Phasing root X₀ levels q Z₁ Z₂ r y b₀ D₀ R κ ρ r₀ seen)
    (s₀ : SideScale Z₂ y b₀ levels γ) (h₁ : 0 ≤ κ) (h₂ : 0 ≤ ρ)
    (ht : t ∈ levels) (hn : t ∉ seen)
    (f₀ : Deployment g (binAt b₀ Z₂ t) r (g.stageSites root X₀ levels q)
      (fun i => κ*y i) D₀ R)

include a₀ s₀ ht h₁ f₀
theorem placement [Nonempty V] (hs : seen ⊆ levels)
    (hρ : κ*((r₀:ℚ)+1)*(2*γ) ≤ ρ) :
    ∃ d : ι → V,f₀.endsAt d (g.highSites root X₀ levels q t ∪ g.vertices (q t).body) ρ := by
  have h : ∀ i ∈ binAt b₀ Z₂ t,
      g.nearby (g.highSites root X₀ levels q t ∪ g.vertices (q t).body) (f₀.stop i) (ρ*y i) := by
    intro i hi
    rw [← previous ht]
    exact nearby_in (Fabric.near a₀ t ht _ (f₀.lands _ hi)) (Subset.refl _) (climb s₀ h₁ hs hρ hi)
  unfold nearby at h
  choose! z hz h₀ using h
  exact ⟨z,fun _ hi => ⟨hz _ hi,h₀ _ hi⟩⟩

include hn h₂
theorem new_reach (he : f₀.endsAt s (g.highSites root X₀ levels q t ∪ g.vertices (q t).body) ρ) :
    g.linkedUp ((q t).join (f₀.patch s)) (binAt b₀ Z₁ t ∪ binAt b₀ Z₂ t) r
      (g.highSites root X₀ levels q t) (distancePay κ ρ r₀ (insert t seen) t) := by
  have hr := Fabric.reached a₀ t ht
  rw [bin_excluded hn] at hr
  have hp : 0 ≤ t := (s₀.active _ ht).le
  have heq : distancePay κ ρ r₀ (insert t seen) t =
      (κ+ρ)*t+distancePay κ ρ r₀ seen t := by simp [distancePay,hn,mul_add,add_comm]
  rw [heq]
  exact f₀.connected he h₁ h₂ hp
    (fun i hi => (s₀.covers _ (bin_iff.mp hi).1).trans_eq (bin_iff.mp hi).2)
    hr (by simp [distancePay,hn];positivity)

omit h₂ in
theorem new_approach (hseen : seen ⊆ levels) (s : ι → V) (u : ℚ) (hu : u ∈ levels) :
    g.nearbyHigh root X₀ levels (patchIn q t (f₀.patch s)) u
      (headroom κ r₀ levels (insert t seen) u) := by
  have hp := (s₀.active t ht).le
  apply (Fabric.near a₀ u hu).update ht hn (mul_nonneg h₁ hp)
  · exact mul_nonneg h₁ (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (s₀.height_nn (Subset.refl _) u)) (s₀.height_nn hseen u))
  exact fun _ hx => f₀.to_sites hx (fun _ hi =>
    mul_le_mul_of_nonneg_left ((s₀.covers _ (bin_iff.mp hi).1).trans_eq (bin_iff.mp hi).2) h₁)

end Phasing

end
end R85.Net


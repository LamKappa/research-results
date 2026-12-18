import RP.SF85.AddStage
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


def Woven (g : Net V E D) (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (q : Rack V E) (Z : Finset ι) (r : ι → V) (y b₀ : ι → ℚ)
    (D₀ R κ ρ : ℚ) (r₀ : ℕ) :=
  g.Fabric root X₀ levels q Z r y b₀ D₀ R κ
    (distancePay κ ρ r₀ ∅) (headroom κ r₀ levels ∅)

variable {g}
namespace Woven
variable (a₀ : g.Woven root X₀ levels q Z₁ r y b₀ D₀ R κ ρ r₀)
    (s₀ : SideScale Z₂ y b₀ levels γ) (h₁ : 0 ≤ κ) (h₂ : 0 ≤ ρ)
    (hd : Disjoint Z₁ Z₂) (hρ : κ*((r₀:ℚ)+1)*(2*γ) ≤ ρ)
    (hD : 0 ≤ D₀) (w : ℚ → ℚ)
    (hw : ∀ t ∈ levels,g.ReadyAt F U Z₂ r y b₀ D₀ κ R w t)
    (hu : U ⊆ g.stageSites root X₀ levels q)

include a₀ s₀ h₁ h₂ hd hρ hD hw hu

theorem apply_all [Nonempty V] (hs : seen ⊆ levels) :
    ∃ q',g.Phasing root X₀ levels q' Z₁ Z₂ r y b₀ D₀ R κ ρ r₀ seen ∧
       U ⊆ g.stageSites root X₀ levels q' ∧
       (∀ B : Finset ℚ, raw root B q ⊆ raw root B q') ∧
       g.spill root levels q' F D₀ ≤ g.spill root levels q F D₀+
         ∑ t ∈ seen,(w t+D₀*ρ*∑ i ∈ binAt b₀ Z₂ t,y i) := by
  induction seen using Finset.induction_on with
  | empty =>
    have he : included Z₁ Z₂ b₀ ∅ = Z₁ := by simp [included]
    refine ⟨q,?_,hu,fun _ => Subset.refl _,by simp⟩
    rw [Phasing,he]
    exact a₀
  | @insert t S hn ih =>
    obtain ⟨ht,hS⟩ := insert_subset_iff.mp hs
    obtain ⟨q₀,h,hg,hm,hc⟩ := ih hS
    obtain ⟨q',h',hg',hm',hc'⟩ := h.add_level s₀ h₁ h₂ ht hn hS hd hρ hD w (hw t ht) hg
    refine ⟨q',h',hg',fun B => (hm B).trans (hm' B),hc'.trans ?_⟩
    rw [sum_insert hn]
    linarith only [hc]

theorem finish [Nonempty V] :
    ∃ q',g.Woven root X₀ levels q' (Z₁ ∪ Z₂) r y b₀ D₀ R κ ρ (r₀+1) ∧
       U ⊆ g.stageSites root X₀ levels q' ∧
       (∀ B : Finset ℚ, raw root B q ⊆ raw root B q') ∧
       g.spill root levels q' F D₀ ≤ g.spill root levels q F D₀+
         (∑ t ∈ levels,w t)+D₀*ρ*∑ i ∈ Z₂,y i := by
  obtain ⟨q',h,hg,hm,hc⟩ := a₀.apply_all s₀ h₁ h₂ hd hρ hD w hw hu (Subset.refl _)
  refine ⟨q',?_,hg,hm,?_⟩
  · have he : included Z₁ Z₂ b₀ levels=Z₁ ∪ Z₂ := by
      rw [included,filter_true_of_mem s₀.place]
    rw [Phasing,he] at h
    refine ⟨h.stack,h.fits,?_,?_⟩
    · intro t ht
      simpa [distancePay,ht] using h.reached _ ht
    intro t ht
    simpa [headroom,show heightAt ∅ t=0 by simp [heightAt,levelsBelow],add_mul,add_comm] using h.near _ ht
  rw [sum_add_distrib,← mul_sum,s₀.weight_bins,←add_assoc] at hc
  exact hc
end Woven

end
end R85.Net


import RP.SF85.AddBound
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
namespace Phasing
variable (a₀ : g.Phasing root X₀ levels q Z₁ Z₂ r y b₀ D₀ R κ ρ r₀ seen)
    (s₀ : SideScale Z₂ y b₀ levels γ) (h₁ : 0 ≤ κ) (h₂ : 0 ≤ ρ)
    (ht : t ∈ levels) (hn : t ∉ seen)
    (f₀ : Deployment g (binAt b₀ Z₂ t) r (g.stageSites root X₀ levels q)
      (fun i => κ*y i) D₀ R)

include a₀ s₀ h₁ h₂ ht hn f₀
theorem add_for (hs : seen ⊆ levels) (hd : Disjoint Z₁ Z₂)
    (he : f₀.endsAt s (g.highSites root X₀ levels q t ∪ g.vertices (q t).body) ρ) :
    g.Phasing root X₀ levels (patchIn q t (f₀.patch s)) Z₁ Z₂ r y b₀ D₀ R κ ρ r₀
      (insert t seen) := by
  have hchange (v : ℚ) (hv : v ≠ t) :
      binAt b₀ (included Z₁ Z₂ b₀ (insert t seen)) v =
       binAt b₀ (included Z₁ Z₂ b₀ seen) v := by
    ext i
    simp only [bin_iff,included,mem_union,mem_filter,mem_insert]
    grind
  refine ⟨(Fabric.stack a₀).extend (z₀:=f₀.patch s) ht (f₀.guard.more (f₀.marked s))
    f₀.fresh (f₀.faces.more (f₀.marked s)),?_,?_,a₀.new_approach s₀ h₁ ht hn f₀ hs s⟩
  · intro v hv
    have hfit := Fabric.fits a₀ _ hv
    by_cases h : v=t
    · subst v
      rw [patch_here,bin_included (mem_insert_self ..)]
      rw [bin_excluded hn] at hfit
      exact hfit.join (f₀.fits he) (hd.mono (bin_sub ..) (bin_sub ..))
    rw [patch_else _ h,hchange _ h]
    exact hfit
  intro v hv
  by_cases h : v=t
  · subst v
    rw [patch_here,bin_included (mem_insert_self ..),high_fixed]
    exact a₀.new_reach s₀ h₁ h₂ ht hn f₀ he
  rw [patch_else _ h,hchange _ h]
  exact (Fabric.reached a₀ _ hv).more stage_le (by simp [distancePay,h])

omit f₀ in
theorem add_level [Nonempty V] (hs : seen ⊆ levels) (hd : Disjoint Z₁ Z₂)
    (hρ : κ*((r₀:ℚ)+1)*(2*γ) ≤ ρ)
    (hD : 0 ≤ D₀) (w : ℚ → ℚ)
    (hw : g.ReadyAt F U Z₂ r y b₀ D₀ κ R w t)
    (hu : U ⊆ g.stageSites root X₀ levels q) :
    ∃ q',g.Phasing root X₀ levels q' Z₁ Z₂ r y b₀ D₀ R κ ρ r₀ (insert t seen) ∧
       U ⊆ g.stageSites root X₀ levels q' ∧
       (∀ B : Finset ℚ, raw root B q ⊆ raw root B q') ∧
       g.spill root levels q' F D₀ ≤ g.spill root levels q F D₀+
         (w t+D₀*ρ*∑ i ∈ binAt b₀ Z₂ t,y i) := by
  obtain ⟨f,hf⟩ := hw _ hu
  obtain ⟨s,he⟩ := a₀.placement s₀ h₁ ht f hs hρ
  refine ⟨_,a₀.add_for s₀ h₁ h₂ ht hn f hs hd he,hu.trans stage_le,?_,
    (g.spill_added (z₀:=f.patch s) ht hD).trans (add_le_add le_rfl ?_)⟩
  · intro B
    by_cases hb : t ∈ B
    · rw [patch_raw hb];exact subset_union_left
    rw [raw_away hb]
  have hv := mul_le_mul_of_nonneg_left (f.paid he) hD
  change D₀*(g.bill (f.frame \ F)+g.fare (f.patch s).legs) ≤ _
  linarith only [hv,hf]

end Phasing

end
end R85.Net


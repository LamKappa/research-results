import RP.SF167.LayerFees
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


def nearbyHigh (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (q : Rack V E) (t c : ℚ) :=
  ∀ x ∈ g.stageSites root X₀ levels q,g.nearby (g.stageSites root X₀ (atLeast levels t) q) x c

structure Fabric (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (q : Rack V E) (Z : Finset ι) (r : ι → V) (y b₀ : ι → ℚ)
    (D₀ R κ : ℚ) (rate range₀ : ℚ → ℚ) : Prop where
  stack : g.Stack root X₀ levels q D₀ R
  fits : ∀ t ∈ levels,g.Fits (q t) (binAt b₀ Z t) r y κ
  reached : ∀ t ∈ levels,g.linkedUp (q t) (binAt b₀ Z t) r (g.highSites root X₀ levels q t) (rate t)
  near : ∀ t ∈ levels,g.nearbyHigh root X₀ levels q t (range₀ t)

def emptyRack (V E : Type) : Rack V E := fun _ => Patch.blank V E

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp] theorem raw_blank (root : Finset E) (levels : Finset ℚ) :
    raw root levels (emptyRack V E)=root := by simp [raw,emptyRack,Patch.blank]

omit [Fintype V] [DecidableEq E] [Fintype E] in
@[simp] theorem posts_blank (X₀ : Finset V) (levels : Finset ℚ) :
    postsAt X₀ levels (emptyRack V E)=X₀ := by simp [postsAt,emptyRack,Patch.blank]

omit [DecidableEq ι] in
theorem fabric_blank (hg : g.Guard root X₀ D₀ R) (levels : Finset ℚ)
    (r : ι → V) (y b₀ : ι → ℚ) (κ ρ : ℚ) :
    g.Fabric root X₀ levels (emptyRack V E) ∅ r y b₀ D₀ R κ
      (distancePay κ ρ 0 ∅) (headroom κ 0 levels ∅) := by
  constructor
  · refine ⟨?_,?_⟩
    · intro s _
      rw [raw_blank,posts_blank]
      exact hg
    simp [emptyRack,Patch.blank]
  · intro t _
    simpa only [binAt,filter_empty,emptyRack] using g.fits_blank r y κ
  · simp [linkedUp,sites,vertices,emptyRack,Patch.blank,binAt]
  intro t ht x hx
  simp only [stageSites,raw_blank] at hx ⊢
  exact ⟨_,hx,(g.within_self _).mono (by simp [headroom,heightAt,levelsBelow])⟩

variable {g}
omit [Fintype V] [Fintype E] in
theorem nearbyHigh.update
    (h : g.nearbyHigh root X₀ levels q t (headroom κ r₀ levels seen t))
    (hu : c ∈ levels) (hn : c ∉ seen)
    (h0 : 0 ≤ κ*c) (hh : 0 ≤ headroom κ r₀ levels seen t)
    (h1 : ∀ x ∈ g.vertices z₀.body, g.nearby (g.stageSites root X₀ levels q) x (κ*c)) :
    g.nearbyHigh root X₀ levels (patchIn q c z₀) t (headroom κ r₀ levels (insert c seen) t) := by
  intro x hx
  rw [stage_adding hu] at hx
  rw [rise_step hn]
  rcases mem_union.mp hx with h2|h2
  · refine nearby_in (h _ h2) stage_le (le_add_of_nonneg_right ?_)
    split <;> first | assumption | exact le_rfl
  split
  next hl =>
    obtain ⟨v,hv,hv'⟩ := h1 _ h2
    obtain ⟨w,hw,hw'⟩ := h _ hv
    exact ⟨_,stage_le hw,(hv'.trans hw').mono (add_comm ..).le⟩
  next hl =>
    have ht : c ∈ atLeast levels t := mem_filter.mpr ⟨hu,le_of_not_gt hl⟩
    rw [stage_adding ht,add_zero]
    exact ⟨_,mem_union_right _ h2,(g.within_self _).mono hh⟩

end
end R67.Net

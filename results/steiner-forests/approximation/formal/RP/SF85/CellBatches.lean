import RP.SF85.CellOrder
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

namespace Stops
variable {s : g.Stops f Z U X q t c} {h : g.Posts K A}

namespace Cohort
variable (batch : s.Cohort h Z₁ k n m d b₁) {ids : Finset ι}
include batch

theorem to_order (hf : g.forest F) (hk : K ⊆ F) (hsub : Z₁ ⊆ Z₂) :
    s.Ordered F h Z₁ Z₂ k b₁ (s.sameBlock K A) := by
  constructor
  · intro i hi
    exact g.at_label (g.strand_at A (batch.vertex (i,headArm) (tip_iff.mpr hi)))
  · intro W hW
    refine ⟨(filter_subset _ _).trans batch.sub,(filter_subset _ _).trans hsub,
      fun _ hx => batch.aisle hf hk hx,?_⟩
    intro J hJ hn
    let label := s.slot h n m d
    obtain ⟨i,hi,hmin⟩ := exists_min_image J label hn
    let I := J.filter fun j => label j=label i
    have hs : I ⊆ J := filter_subset _ _
    have hI (j) (hj : j ∈ I) := show label j=label i from (mem_filter.mp hj).2
    obtain ⟨hb,hr⟩ := batch.fits_now hf hk (hs.trans hJ)
      (fun _ hj _ hk => (hI _ hj).trans (hI _ hk).symm)
    refine ⟨I,hs,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,hb,hr,?_⟩
    intro x hx y hy
    have hx' := (hs.trans hJ)
    have hy' := (show J \ I ⊆ J from sdiff_subset).trans hJ
    apply batch.precedence hf hk (s.yards_sub hx' hx) (s.yards_sub hy' hy)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have hl (w) (hw : w ∈ tips J) := batch.located w
      (tip_iff.mpr (mem_filter.mp (hJ (tip_iff.mp hw))).1)
    rw [hl u (tips_sub hs hu),hl v (tips_sub sdiff_subset hv)]
    have h1 := hI _ (tip_iff.mp hu)
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp (tip_iff.mp hv)
    exact h1.trans_lt (lt_of_le_of_ne (hmin _ hv₁)
      (fun h => hv₂ (mem_filter.mpr ⟨hv₁,h.symm⟩)))
  exact fun _ _ _ _ he => disjoint_left.mpr fun _ hx hy =>
    he ((batch.road hx).1.symm.trans (batch.road hy).1)

end Cohort

end Stops

end
end R85.Net


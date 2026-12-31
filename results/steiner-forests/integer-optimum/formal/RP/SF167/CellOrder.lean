import RP.SF167.Cars
namespace R67.Net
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

omit [DecidableEq ι] in
theorem aisle (hf : g.forest F) (hk : K ⊆ F)
    (hx : x ∈ s.yards (cellFor Z₁ (s.sameBlock K A) W₁)) :
    g.between F (h.head W₁) x (h.tail W₁) := by
  obtain ⟨he,hx'⟩ := batch.road hx
  have hu := g.strand_at A hx'
  rw [he] at hu
  rw [between,←g.sub_path_eq hf (h.ready W₁ (g.at_label hu)) hk]
  exact h.onTop (g.forest_sub hf hk) hu

omit [DecidableEq ι] in
theorem fits_now (hf : g.forest F) (hk : K ⊆ F)
    (hI : ids ⊆ cellFor Z₁ (s.sameBlock K A) W₁)
    (he : ∀ i ∈ ids,∀ j ∈ ids, s.slot h n m d i=s.slot h n m d j) :
    ids.card ≤ k ∧ ∀ x ∈ s.yards ids,∀ y ∈ s.yards ids,room g f b₁ x y ids := by
  have hs : ids ⊆ Z₁ := hI.trans (filter_subset _ _)
  have hv (x) (hx : x ∈ s.yards ids) (y) (hy : y ∈ s.yards ids) :
      g.within x y ((n:ℚ)*d) := by
    obtain ⟨h₁,h₂⟩ := batch.road (s.yards_sub hI hx)
    obtain ⟨h₃,h₄⟩ := batch.road (s.yards_sub hI hy)
    refine h.same_cell (m:=m) (g.forest_sub hf hk) batch.scale batch.cycles h₂ h₄ (h₁.trans h₃.symm) ?_
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (batch.located _ (tips_sub hs hv)).trans ((he _ (tip_iff.mp hv) _ (tip_iff.mp hw)).trans
      (batch.located _ (tips_sub hs hw)).symm)
  have hx (z) (hz : z ∈ s.yards ids) (i) (hi : i ∈ ids) : Link g (g.ask (f i center)).1 z b₁ := by
    have hj : (i,headArm) ∈ tips ids := tip_iff.mpr hi
    have ht := (s.close _ (tips_sub (hs.trans batch.sub) hj)).trans
      (hv _ (mem_image_of_mem _ hj) _ hz)
    exact ht.link.weaken ((mul_le_of_le_one_left ht.nn (by norm_num [R67.p])).trans batch.small)
  exact ⟨batch.pack _ hs hv,fun _ hv _ hw => ⟨fun i hi => (hx _ hv i hi).symm,hx _ hw⟩⟩

omit [DecidableEq ι] in
theorem precedence (hf : g.forest F) (hk : K ⊆ F)
    (hx : x ∈ s.yards (cellFor Z₁ (s.sameBlock K A) W₁))
    (hy : y ∈ s.yards (cellFor Z₁ (s.sameBlock K A) W₁))
    (hxy : h.location n m d x < h.location n m d y) :
    x ≠ y ∧ priorTo g F (h.head W₁) x y := by
  refine ⟨fun e => hxy.ne (congrArg _ e),?_⟩
  obtain ⟨hx',hx⟩ := batch.road hx
  obtain ⟨hy',hy⟩ := batch.road hy
  have h1 := g.strand_at A hx
  have h2 := g.strand_at A hy
  rw [hx'] at h1
  rw [hy'] at h2
  have h3 := h.onTop (g.forest_sub hf hk) h1
  have h4 := h.onTop (g.forest_sub hf hk) h2
  rw [priorTo,←g.sub_path_eq hf (g.between_walk h3) hk,
    ←g.sub_path_eq hf (g.between_walk h4) hk]
  refine (g.path_order (h.ready _ (g.at_label h1)) h3 h4).resolve_right fun h' =>
    hxy.not_ge (h.step_back batch.scale ?_)
  rw [Posts.addrOf,Posts.addrOf,hx',hy']
  exact g.bill_mono h'

end Cohort

end Stops

end
end R67.Net

import RP.SF165.Supply.Fields
import RP.SF167.CoordinateCell

/-! Cells of a physical tree. The common radius includes the extra
two diameter allowances used in C16. -/

/- Cars -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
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
open R65.Supply.Sale
open R67.Parcel (Supplied shifted shifted_cells)

namespace Stops
variable {s : g.Stops f Z U X q t c} {h : g.Posts K A}


def sameBlock (s : g.Stops f Z U X q t c) (K : Finset E) (A : Finset V)
    (i : ι) := g.strandAt K A (s.site (i,headArm))

def slot (s : g.Stops f Z U X q t c) (h : g.Posts K A) (n m : ℕ) (d : ℚ)
    (i : ι) := h.location n m d (s.site (i,headArm))

structure Stays (s : g.Stops f Z U X q t c) (h : g.Posts K A)
    (Z₁ : Finset ι) (k n : ℕ) (d b₁ : ℚ) : Prop where
  sub : Z₁ ⊆ Z
  scale : 0 < d
  cycles : 0 < n
  small : t+(n:ℚ)*d ≤ b₁
  vertex : ∀ z ∈ tips Z₁,s.site z ∈ g.vertices K
  same : ∀ z ∈ tips Z₁,g.strandAt K A (s.site z)=s.sameBlock K A z.1
  far : ∀ z ∈ tips Z₁,∀ z' ∈ tips Z₁,z.1=z'.1 → h.addrOf (s.site z)-h.addrOf (s.site z') ≤ d
  pack : ∀ I ⊆ Z₁,(∀ x ∈ s.yards I,∀ y ∈ s.yards I,g.within x y ((n:ℚ)*d)) →
     I.card ≤ k

structure Cohort (s : g.Stops f Z U X q t c) (h : g.Posts K A)
    (Z₁ : Finset ι) (k n m : ℕ) (d b₁ : ℚ) : Prop extends s.Stays h Z₁ k n d b₁ where
  located : ∀ z ∈ tips Z₁, h.location n m d (s.site z)=s.slot h n m d z.1

theorem Stays.keep (h₀ : s.Stays h Z₁ k n d b₁)
    (hn : ∀ i ∈ Z₁,0 ≤ y₀ i) (hn' : 1 ≤ (n:ℚ)*prec) :
    ∃ j < n,∃ I ⊆ Z₁,s.Cohort h I k n j d b₁ ∧
      ∑ i ∈ Z₁ \ I,y₀ i ≤ prec*∑ i ∈ Z₁,y₀ i := by
  let r (z : Arm) (i : ι) := h.markAt d (s.site (i,z))
  have hx (x y : Arm) (i) (hi : i ∈ Z₁) : r x i ≤ r y i + 1 :=
    h.index_near h₀.scale (h₀.far (i,x) (tip_iff.mpr hi) (i,y) (tip_iff.mpr hi) rfl)
  have ne : (univ : Finset Arm).Nonempty := ⟨headArm,mem_univ _⟩
  choose lo hlo using fun i => exists_min_image _ (fun b => r b i) ne
  choose hi hhi using fun i => exists_max_image _ (fun b => r b i) ne
  obtain ⟨j,hj,I,hs,hl,hc⟩ := shifted_cells (u:=fun i => r (hi i) i) (v:=fun i => r (lo i) i)
    h₀.cycles (fun i he => hx _ _ i he) (fun i he => hx _ _ i he) hn
  have ht := tips_sub hs
  refine ⟨j,hj,I,hs,⟨⟨hs.trans h₀.sub,h₀.scale,h₀.cycles,h₀.small,fun _ h => h₀.vertex _ (ht h),
    fun _ h => h₀.same _ (ht h),fun _ h _ h' => h₀.far _ (ht h) _ (ht h'),
    fun _ h => h₀.pack _ (h.trans hs)⟩,?_⟩,?_⟩
  · rintro ⟨i,b⟩ hb
    have hw : i ∈ I := tip_iff.mp hb
    have hu (z : Arm) : shifted n j (r z i) = shifted n j (r (lo i) i) := by
      have h1 : r (lo i) i ≤ r z i := (hlo i).2 z (mem_univ _)
      have h2 : r z i ≤ r (hi i) i := (hhi i).2 z (mem_univ _)
      have h3 := hx (hi i) (lo i) i (hs hw)
      rcases (show r z i=r (lo i) i ∨ r z i=r (hi i) i by omega) with he|he
      · rw [he]
      rw [he];exact hl i hw
    exact (hu b).trans (hu headArm).symm
  have hp : (0:ℚ) < n := by exact_mod_cast h₀.cycles
  exact hc.trans ((div_le_iff₀' hp).mpr (by rw [←mul_assoc];exact le_mul_of_one_le_left (sum_nonneg hn) hn'))

namespace Cohort
variable (batch : s.Cohort h Z₁ k n m d b₁)
include batch

omit [DecidableEq ι] in
theorem stamped (hi : i₀ ∈ Z₁) (z : Arm) :
    g.strandAt K A (s.site (i₀,z)) = s.sameBlock K A i₀ ∧
    h.location n m d (s.site (i₀,z)) = s.slot h n m d i₀ :=
  ⟨batch.same _ (tip_iff.mpr hi),batch.located _ (tip_iff.mpr hi)⟩

omit [DecidableEq ι] in
theorem road (he : x ∈ s.yards (cellFor Z₁ (s.sameBlock K A) W₁)) :
    g.strandAt K A x=W₁ ∧ x ∈ g.vertices K := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hh⟩ := mem_filter.mp (tip_iff.mp hz)
  exact ⟨(batch.same z (tip_iff.mpr hi)).trans hh,batch.vertex z (tip_iff.mpr hi)⟩

end Cohort

end Stops

end
end R65.Supply.Net

/- CellOrder -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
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
open R65.Supply.Sale
open R67.Parcel (Supplied)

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
    ids.card ≤ k ∧ ∀ x ∈ s.yards ids,∀ y ∈ s.yards ids,central g f b₁ x y ids := by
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
  have hx (z) (hz : z ∈ s.yards ids) (i) (hi : i ∈ ids) : Link g (g.ask (f i center)).1 z (Cfg.phys*b₁) := by
    have hj : (i,headArm) ∈ tips ids := tip_iff.mpr hi
    have ht := (s.close _ (tips_sub (hs.trans batch.sub) hj)).trans
      (hv _ (mem_image_of_mem _ hj) _ hz)
    exact (valued ht).weaken (mul_le_mul_of_nonneg_left batch.small phys_pos.le)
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
end R65.Supply.Net

/- CellBatches -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Stops Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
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
open R65.Supply.Sale
open R67.Parcel (Supplied)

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
end R65.Supply.Net

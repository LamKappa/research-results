import RP.SF85.RoadMap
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

namespace Surface
variable (field : g.Surface f y₀ Z K A t R₀ β lamp)
  (s : g.Stops f Z U X q (lamp.lift*t) c)
include field

omit [Fintype V] [Fintype E] [DecidableEq ι] in
theorem pair_face (hi : i₀ ∈ Z) (b d : Arm) :
    g.within (g.endsAt f (i₀,b)) (g.endsAt f (i₀,d)) (lamp.M*t) := by
  exact field.localPair _ hi b d

include s
omit [DecidableEq ι] in
theorem both_close (hi : i₀ ∈ Z) (b d : Arm) :
    g.within (s.site (i₀,b)) (s.site (i₀,d)) (lamp.contact*t) := by
  rw [Gauge.contact,add_mul,add_mul]
  exact ((s.close (i₀,b) (tip_iff.mpr hi)).symm.trans (field.pair_face hi b d)).trans
    (s.close (i₀,d) (tip_iff.mpr hi))

variable (hu : U ⊆ g.sites K A)
include hu

omit [DecidableEq ι] in
theorem position (h : g.Posts K A) (hz : z₀ ∈ tips (remaining h f Z lamp t)) :
    let W := g.strandAt K A (s.site z₀)
    W ∈ g.labelsOf K A ∧ s.site z₀ ∈ g.vertices (g.strand K A W) ∧
    ¬g.onRim (s.site z₀) (h.head W) (h.tail W) (lamp.D*(lamp.contact*t)) := by
  intro W
  have hs := g.strand_at A (field.reached_stop s h hu hz)
  have hl := g.at_label hs
  have hb : lamp.lift*t+lamp.D*(lamp.contact*t) ≤ lamp.guard*t := by
    rw [←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right lamp.wide_left field.positive.le
  have hn := far_stop s h hz hb
  refine ⟨hl,g.mem_vertices.mpr hs,?_⟩
  rintro (hx|hx)
  · exact hn ⟨_,mem_union_right _ (h.start_stop hl).1,hx⟩
  exact hn ⟨_,mem_union_right _ (h.start_stop hl).2,hx⟩

omit [DecidableEq ι] in
theorem same_segment (h : g.Posts K A) {z₁ : ι × Arm}
    (hz : z₀ ∈ tips (remaining h f Z lamp t)) (hz' : z₁ ∈ tips (remaining h f Z lamp t))
    (he : z₀.1=z₁.1) :
    g.strandAt K A (s.site z₀)=g.strandAt K A (s.site z₁) ∧
      h.addrOf (s.site z₀)-h.addrOf (s.site z₁) ≤ lamp.tick*t := by
  obtain ⟨h₁,hx,hx'⟩ := field.position s hu h hz
  obtain ⟨h₂,hy,hy'⟩ := field.position s hu h hz'
  have hw : g.within (s.site z₀) (s.site z₁) (lamp.contact*t) := by
    have w := field.both_close s (mem_filter.mp (tip_iff.mp hz)).1 z₀.2 z₁.2
    change g.within (s.site z₀) (s.site (z₁.1,z₁.2)) _
    rw [←he]; exact w
  have hR := (mul_le_mul_of_nonneg_right lamp.safe field.positive.le).trans field.reach
  have hl : g.strandAt K A (s.site z₀)=g.strandAt K A (s.site z₁) := by
    by_contra hn
    exact (field.geometry.apart _ _ _ (h.runIn h₁) _ _ _ (h.runIn h₂)
      (g.separate_strands _ _ hn) _ hx _ hy _ hR hw).elim hx' hy'
  rw [←hl] at hy
  have hf := field.geometry.intrinsic (h.runIn h₁) hy hx hw.symm
  have hk := (g.bill_mono (g.path_triangle K (h.head (g.strandAt K A (s.site z₀)))
    (s.site z₁) (s.site z₀))).trans (g.union_le ..)
  refine ⟨hl,?_⟩
  rw [Posts.addrOf,Posts.addrOf,←hl,Gauge.tick,mul_assoc]
  linarith only [hk,hf]

end Surface

end
end R85.Net


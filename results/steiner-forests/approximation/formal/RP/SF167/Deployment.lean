import RP.SF167.LightPlan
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


structure Deployment (g : Net V E D) (Z : Finset ι) (r : ι → V) (U : Finset V)
    (m : ι → ℚ) (D₀ R : ℚ) where
  frame : Finset E
  marks : Finset V
  bend : ι → V
  stop : ι → V
  guard : g.Guard frame marks D₀ R
  size : marks.card ≤ 20*Z.card
  starts : ∀ i ∈ Z, r i ∈ marks
  turns : ∀ i ∈ Z, bend i ∈ marks
  lands : ∀ i ∈ Z, stop i ∈ U
  reaches : ∀ i ∈ Z, g.walk univ (bend i) (stop i)
  paths : ∀ i ∈ Z,g.shortIn frame (r i) (bend i) (m i-g.metric (bend i) (stop i))
  placed : ∀ e ∈ frame,∃ i ∈ Z,e ∈ g.path frame (r i) (bend i)
  fresh : g.independent frame U
  faces : g.Faces frame marks U D₀

variable {g} {R' : ℚ}

namespace Deployment
variable (p₀ : Deployment g Z r U m D₀ R)

def hooks (p₀ : Deployment g Z r U m D₀ R) :=
  Z.image fun i => (p₀.bend i,p₀.stop i)
def used (p₀ : Deployment g Z r U m D₀ R) :=
  p₀.frame
def part (p₀ : Deployment g Z r U m D₀ R) (i : ι) := g.path p₀.frame (r i) (p₀.bend i)

theorem forward (i) (hi : i ∈ Z) :
    g.walk p₀.frame (r i) (p₀.bend i) ∧
    g.bill (p₀.part i)+g.metric (p₀.bend i) (p₀.stop i) ≤ m i := by
  obtain ⟨F,hf,hw,hc⟩ := p₀.paths i hi
  exact ⟨g.lift_walk hw hf,le_sub_iff_add_le.mp ((g.bill_mono (g.path_min hw hf)).trans hc)⟩

theorem whereabouts (i) (hi : i ∈ Z) : g.within (r i) (p₀.stop i) (m i) := by
  have h1 := (p₀.paths _ hi).base
  have h2 := g.metric_route (p₀.reaches i hi)
  exact (h1.trans h2).mono (sub_add_cancel _ _).le

theorem locate (he : e ∈ p₀.frame) :
    ∃ i ∈ Z,e ∈ p₀.part i ∧ ∀ x, g.edgeEnd e x →
      g.within x (r i) (m i) ∧ g.within x (p₀.stop i) (m i) := by
  obtain ⟨i,hi,h⟩ := p₀.placed _ he
  obtain ⟨hw,hb⟩ := p₀.forward _ hi
  refine ⟨i,hi,h,fun x hx => ?_⟩
  have hc := g.path_contact p₀.guard.forest hw h
  have hm : g.walk (p₀.part i) x (r i) := hx.elim (fun h => h.symm ▸ hc.1) (fun h => h.symm ▸ hc.2)
  have ht : g.within x (p₀.bend i) (g.bill (p₀.part i)) :=
    ⟨_,g.walk_trans hm (g.path_walk p₀.guard.forest hw),le_rfl⟩
  exact ⟨⟨_,hm,(le_add_of_nonneg_right (g.metric_nn ..)).trans hb⟩,
    (ht.trans (g.metric_route (p₀.reaches _ hi))).mono hb⟩

theorem to_sites (hy : y ∈ g.vertices p₀.frame) (hh : ∀ i ∈ Z,m i ≤ t) :
    g.nearby U y t := by
  obtain ⟨e,he,hy⟩ := g.mem_vertices.mp hy
  obtain ⟨i,hi,_,hs⟩ := p₀.locate he
  exact ⟨_,p₀.lands _ hi,(hs _ hy).2.mono (hh _ hi)⟩

theorem updated (hc : g.Guard F X D₀ R) (hs : g.vertices F ⊆ U) :
    g.Guard (F ∪ p₀.frame) (X ∪ p₀.marks) D₀ R :=
  hc.append p₀.guard hs p₀.fresh p₀.faces

end Deployment

end
end R67.Net

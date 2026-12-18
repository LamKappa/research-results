import RP.SF85.RootService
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

variable {γ : ℚ} {levels L₁ L₂ : Finset ℚ} {Q₀ : Rack V E} {X₀ : Finset V} {root : Finset E}
    {mapQ : ℚ → V → V → ℚ} {pr : V × V → ℚ} {T₀ : ℚ} {A₁ : Finset D} 


variable {Ω : ℕ} [DecidableEq D]

def zoneCount (l : Gauge) := 2*l.error+8*l.radius

theorem zone_nn (l : Gauge) : 0 ≤ zoneCount l :=
  add_nonneg (mul_nonneg (by norm_num) l.error_pos.le) (mul_nonneg (by norm_num) l.radius_pos.le)

structure Sized (lamp : Gauge) (n Ω : ℕ) (γ : ℚ) : Prop where
  cut : Source.TrimRule lamp.D lamp.M γ lamp.spread n lamp.N Ω (4*(n+Ω^lamp.N*Sweep.width))
  fee : zoneCount lamp * 2*((n:ℚ)+1) ≤ prec*Ω

omit [Fintype V] [DecidableEq V] in
theorem Sized.total (hw : Sized lamp n Ω γ) {u : ℚ} (hpeak : peak id levels ≤ u/Ω)
    (hT : 0 ≤ T₀) (hX : u*X₀.card ≤ 2*((n:ℚ)+1)*T₀) :
    zoneCount lamp * peak id levels * X₀.card ≤ prec*T₀ := by
  have hp : 0 < (Ω:ℚ) := by exact_mod_cast (show 0 < Ω from hw.cut.steps)
  calc
    _ ≤ zoneCount lamp * (u/Ω) * X₀.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpeak (zone_nn _)) (Nat.cast_nonneg _)
    _ = zoneCount lamp * (u*X₀.card)/Ω := by ring
    _ ≤ _ := (div_le_iff₀ hp).mpr (by
      linarith only [mul_le_mul_of_nonneg_right hw.fee hT,
        mul_le_mul_of_nonneg_left hX (zone_nn lamp)])

omit [DecidableEq D] in
theorem Tower.final_job [Nonempty V] (P₀ : g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ)
    (hw : Sized lamp n Ω γ) (hA : A₁.card ≤ n+Ω^lamp.N*Sweep.width)
    {u : ℚ} (hpeak : peak id levels ≤ u/Ω)
    (hX : u*(g.important A₁).card ≤ 2*((n:ℚ)+1)*T₀)
    (hT : ∑ i ∈ Z, y₀ i ≤ T₀)
    (hpr : g.Published (mapQ (peak id levels)) pr (4*(lamp.radius*peak id levels)))
    (hg : Source.Drawing g f y₀ b₀ Z A₁ levels lamp.M lamp.D (lamp.spread*(u/Ω)) lamp.N root Q₀) :
    g.Job pr A₁ (4*(n+Ω^lamp.N*Sweep.width)) (Source.netDebit u₀ T₀ root levels Q₀ Z g) := by
  obtain ⟨r,hr,h₁,h₂⟩ := hg.built
  have hn := (sum_nonneg fun _ h => (P₀.scale.positive _ h).le).trans hT
  have hc := hw.total hpeak hn hX
  have hb := P₀.root_jobs (root:=root) (Q₀:=Q₀) (A₁:=A₁)
    ⟨h₁,mul_le_mul_of_nonneg_left hpeak lamp.spread_pos.le,hr,h₂⟩ hg.request hpr
  apply hb.relax (Subset.refl _)
  · have := g.important_bound A₁
    omega
  unfold Source.netDebit
  unfold zoneCount at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hT (show 0 ≤ prec from prec_pos.le),
    mul_nonneg (show 0 ≤ prec from prec_pos.le) hn]

structure Folded (g : Net V E D) (f : ι → Pouch D) (y₀ u₀ : ι → ℚ) (Z₂ : Finset ι)
    (pr : V × V → ℚ) (lamp : Gauge) (γ : ℚ) : Prop where
  basic : ∀ v : V × V,g.walk univ v.1 v.2 → pr v ≤ Parcel.direct g v.1 v.2
  slices : ∀ S ⊆ Z₂,∀ d : ℚ,0 < d → (∀ i ∈ S,y₀ i ≤ d) →
    ∃ Z ⊆ S,(∑ i ∈ S \ Z,y₀ i) ≤ prec*(∑ i ∈ S,y₀ i) ∧
     ∃ b₀ levels β mapQ,
       g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ ∧ peak id levels ≤ d ∧
       g.Published (mapQ (peak id levels)) pr (4*(lamp.radius*peak id levels))

omit [DecidableEq D] in
theorem Folded.print [Nonempty V] (h : g.Folded f y₀ u₀ Z₂ pr lamp γ) (hw : Sized lamp n Ω γ) :
    Source.Printed g f y₀ u₀ Z₂ pr lamp.D lamp.M γ lamp.spread n lamp.N Ω (4*(n+Ω^lamp.N*Sweep.width)) := by
  refine ⟨h.basic,?_⟩
  intro S hs u hu ht
  have hp : 0 < (Ω:ℚ) := by exact_mod_cast (show 0 < Ω from hw.cut.steps)
  obtain ⟨I,hI,h₁,b₀,levels,β,φ,tree,hb,hq⟩ := h.slices S hs _ (div_pos hu hp) ht
  refine ⟨I,hI,h₁,b₀,levels,tree.scale,?_⟩
  intro A hA T hT hX J hJ root Q hd
  have he := sum_le_sum_of_subset_of_nonneg hJ (fun _ hi _ => (tree.scale.positive _ hi).le)
  exact (tree.restrict hJ).final_job hw hA hb hX (he.trans hT) hq hd

end
end R85.Net


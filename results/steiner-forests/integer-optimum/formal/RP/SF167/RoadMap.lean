import RP.SF167.Picture
import RP.SF167.CellBatches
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

variable {lamp : Gauge} {h : g.Posts K A} {β β₀ : ℚ}


/-- Local input at the time one public band is removed. -/
structure Surface (g : Net V E D) (f : ι → Pouch D) (y₀ : ι → ℚ) (Z : Finset ι)
    (K : Finset E) (A : Finset V) (t R₀ β : ℚ) (lamp : Gauge) : Prop where
  geometry : g.Guard K A lamp.D R₀
  positive : 0 < t
  reach : lamp.spread*t ≤ R₀
  large : 0 ≤ β
  weight : ∀ i ∈ Z, 0 < y₀ i ∧ t ≤ β*y₀ i
  localPair : ∀ i ∈ Z,∀ x z : Arm,g.within (g.endsAt f (i,x)) (g.endsAt f (i,z)) (lamp.M*t)
  concentrate : ∀ B ⊆ Z,∀ U c,(∀ i ∈ B,g.entered f i U c) →
    ∑ i ∈ B,y₀ i ≤ lamp.force*g.sightBill K U (c+lamp.cloud*t) (lamp.M*t)

def remaining (h : g.Posts K A) (f : ι → Pouch D) (Z : Finset ι) (lamp : Gauge) (t : ℚ) :=
   Z.filter fun i => ¬g.entered f i h.centers (lamp.guard*t)

namespace Surface

variable (field : g.Surface f y₀ Z K A t R₀ β lamp)
  (s : g.Stops f Z U X q (lamp.lift*t) c)

include field
omit [Fintype E] in
theorem many (h : g.Posts K A) :
    ∑ i ∈ Z \ remaining h f Z lamp t,y₀ i ≤ lamp.danger*t*A.card := by
  let B := Z \ remaining h f Z lamp t
  have hb (i) (hi : i ∈ B) : g.entered f i h.centers (lamp.guard*t) := by
    obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
    by_contra hn
    exact hx (mem_filter.mpr ⟨hi,hn⟩)
  have h1 := field.concentrate B sdiff_subset _ _ hb
  rw [←add_mul] at h1
  have hp := field.positive
  have hr : 2*(lamp.zone*t) ≤ R₀ := by rw [←mul_assoc]; exact field.reach
  have h2 := h.many_balls field.geometry lamp.stretch (mul_pos lamp.dist hp).le
    (mul_pos lamp.zone_pos hp).le hr
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 lamp.force_nn)).trans_eq ?_
  unfold Gauge.danger
  ring

omit [Fintype E] [DecidableEq ι] in
theorem single (h : g.Posts K A) (hz : ¬g.nearby h.centers z
    (lamp.outer*t+lamp.D*(2*(lamp.outer*t))))
    (hi : Z₁ ⊆ Z)
    (hc : ∀ i ∈ Z₁,g.entered f i {z} (lamp.radius*t)) :
    ∑ i ∈ Z₁,y₀ i ≤ lamp.density*t := by
  have h1 := field.concentrate Z₁ hi _ _ hc
  rw [←add_mul] at h1
  have hp := field.positive
  have hr : 2*(lamp.outer*t) ≤ R₀ := by
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lamp.outside
      (by norm_num : (0:ℚ) ≤ 2)) hp.le).trans field.reach
  have h2 := h.single_ball field.geometry lamp.D_pos.le (mul_pos lamp.dist hp).le
    (mul_pos lamp.outer_pos hp).le hr hz
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 lamp.force_nn)).trans_eq ?_
  unfold Gauge.density
  ring

include s
omit field [DecidableEq ι] in
theorem far_stop (h : g.Posts K A) (hz : z₀ ∈ tips (remaining h f Z lamp t))
    (hh : lamp.lift*t+d ≤ lamp.guard*t) :
    ¬g.nearby h.centers (s.site z₀) d := by
  obtain ⟨hi,hne⟩ := mem_filter.mp (tip_iff.mp hz)
  rintro ⟨u,hu,hw⟩
  exact hne ⟨z₀.2,u,hu,((s.close _ (tip_iff.mpr hi)).trans hw).mono hh⟩

omit [DecidableEq ι] in
theorem reached_stop (h : g.Posts K A) (hu : U ⊆ g.sites K A)
    (hz : z₀ ∈ tips (remaining h f Z lamp t)) : s.site z₀ ∈ g.vertices K := by
  have hy := s.high _ (tips_sub (show remaining h f Z lamp t ⊆ Z from filter_subset _ _) hz)
  have hhh : lamp.lift*t+0 ≤ lamp.guard*t := by
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right lamp.tick_pos.le).trans lamp.wide_left)
      field.positive.le
  exact (mem_union.mp (hu hy)).resolve_right fun h' =>
    far_stop s h hz hhh ⟨_,mem_union_left _ h',g.within_self _⟩

end Surface

end
end R67.Net

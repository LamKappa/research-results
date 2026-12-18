import RP.SF85.ReachContact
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

include s
omit [DecidableEq ι] in
theorem population (h : g.Posts K A) (hbound : β*lamp.density ≤ k)
    (hi : Z₁ ⊆ remaining h f Z lamp t)
    (hc : ∀ x ∈ s.yards Z₁,∀ y ∈ s.yards Z₁,g.within x y ((lamp.N:ℚ)*(lamp.tick*t))) :
    Z₁.card ≤ k := by
  rcases Z₁.eq_empty_or_nonempty with h₀|⟨i,hi'⟩
  · simp [h₀]
  let v := s.site (i,headArm)
  have hv : v ∈ s.yards Z₁ := mem_image_of_mem _ (tip_iff.mpr hi' : (i,headArm) ∈ tips Z₁)
  have h1 : (i,headArm) ∈ tips (remaining h f Z lamp t) := tip_iff.mpr (hi hi')
  have h2 : lamp.lift*t+(lamp.outer*t+lamp.D*(2*(lamp.outer*t))) ≤ lamp.guard*t := by
    unfold Gauge.guard; apply le_of_eq;ring
  have hsub := hi.trans (filter_subset _ _)
  have h3 (i) (hm : i ∈ Z₁) : g.entered f i {v} (lamp.radius*t) := by
    have hj : (i,headArm) ∈ tips Z₁ := tip_iff.mpr hm
    refine ⟨headArm,v,mem_singleton_self _,?_⟩
    rw [Gauge.radius,add_mul,mul_assoc (lamp.N:ℚ)]
    exact (s.close _ (tips_sub hsub hj)).trans (hc _ (mem_image_of_mem _ hj) v hv)
  have h4 := field.single h (far_stop s h h1 h2) hsub h3
  have h5 : (Z₁.card:ℚ)*t ≤ β*∑ i ∈ Z₁,y₀ i := by
    rw [mul_sum,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ h' => (field.weight _ (hsub h')).2
  have ht := (h5.trans (mul_le_mul_of_nonneg_left h4 field.large)).trans_eq
    (mul_assoc β lamp.density t).symm
  exact_mod_cast (le_of_mul_le_mul_right (ht.trans
    (mul_le_mul_of_nonneg_right hbound field.positive.le)) field.positive)

omit [DecidableEq ι] in
theorem stable (h : g.Posts K A) (hu : U ⊆ g.sites K A) (hbound : β*lamp.density ≤ k) :
    s.Stays h (remaining h f Z lamp t) k lamp.N (lamp.tick*t) (lamp.radius*t) := by
  refine ⟨filter_subset _ _,mul_pos lamp.tick_pos field.positive,lamp.N_pos,?_,
    fun _ he => field.reached_stop s h hu he,?_,
    fun _ hx _ hy he => (field.same_segment s hu h hx hy he).2,
    fun _ hi => field.population s h hbound hi⟩
  · unfold Gauge.radius;apply le_of_eq;ring
  intro z hz
  exact (field.same_segment s hu h hz
    (tip_iff.mpr ((tip_iff (z:=z)).mp hz) : (z.1,headArm) ∈ tips _) rfl).1

theorem organized (h : g.Posts K A) (hu : U ⊆ g.sites K A)
    (hbound : β*lamp.density ≤ k) (hf : g.forest F) (hk : K ⊆ F) (hsub : Z ⊆ Z₂) :
    ∃ I ⊆ Z,s.Ordered F h I Z₂ k (lamp.radius*t) (s.sameBlock K A) ∧
      ∑ i ∈ Z \ I,y₀ i ≤ lamp.danger*t*A.card + prec*∑ i ∈ Z,y₀ i := by
  let Y := remaining h f Z lamp t
  have hY : Y ⊆ Z := filter_subset _ _
  have hn (i) (hi : i ∈ Z) := (field.weight _ hi).1.le
  obtain ⟨j,_,I,hI,he,hc⟩ := (field.stable s h hu hbound).keep
    (fun _ hi => hn _ (hY hi)) lamp.count
  refine ⟨_,hI.trans hY,he.to_order hf hk ((hI.trans hY).trans hsub),?_⟩
  have h0 : Z \ I = Z \ Y ∪ Y \ I := by
    ext i
    simp only [mem_sdiff,mem_union]
    have : i ∈ I → i ∈ Y := fun h => hI h
    have : i ∈ Y → i ∈ Z := fun h => hY h
    tauto
  rw [h0,sum_union (disjoint_sdiff_self_left.mono_right sdiff_subset)]
  exact add_le_add (field.many h) (hc.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hY (fun _ h _ => hn _ h)) prec_pos.le))

end Surface

end
end R85.Net


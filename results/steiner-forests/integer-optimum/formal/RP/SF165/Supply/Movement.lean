import RP.SF165.Supply.Fleet

/-! Paying for a complete geometric layer. -/

/- RoadMap -/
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
end R65.Supply.Net

/- ReachContact -/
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
end R65.Supply.Net

/- LightCell -/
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
    rw [Gauge.radius,add_mul,add_mul,mul_assoc (lamp.N:ℚ)]
    apply within.mono _ (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) lamp.dist.le) field.positive.le))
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
  · unfold Gauge.radius; linarith only [mul_pos lamp.dist field.positive]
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
end R65.Supply.Net

/- ReplaceStrip -/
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

variable {lamp : Gauge} {h : g.Posts K A} {β β₀ : ℚ}


def allowanceRate (y : ι → ℚ) (i : ι) := prec*y i

theorem net_moved (hsub : Z₁ ⊆ Z) (hn : ∀ i ∈ Z,0 ≤ y₀ i)
    (hu : ∀ i ∈ Z,u₀ i ≤ y₀ i)
    (hl : (∑ i ∈ Z \ Z₁,y₀ i) ≤ c+prec*∑ i ∈ Z,y₀ i) :
    discount u₀ (allowanceRate y₀) Z₁ ≤ c+2*prec*(∑ i ∈ Z,y₀ i)-∑ i ∈ Z,u₀ i := by
  have ht := sum_sdiff hsub (f:=u₀)
  have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun _ hi _ => hn _ hi)
  have h2 := sum_le_sum (s:=Z \ Z₁) (fun i hi => hu _ (mem_sdiff.mp hi).1)
  unfold discount allowanceRate
  rw [sum_sub_distrib,←mul_sum]
  linarith only [hl,ht,h2,mul_le_mul_of_nonneg_left h1 (show 0 ≤ prec from prec_pos.le)]

theorem Surface.remove (field : g.Surface f y₀ Z K A t R₀ β lamp)
    (h : g.Posts K A) (st : g.Posts F X) (hf : g.forest F) (hk : K ⊆ F)
    (hx : h.ends ⊆ X) (hu : U ⊆ g.sites K A)
    (s : g.Stops f Z U X q (lamp.lift*t) c)
    (hbound : β*lamp.density ≤ k) (hsub : Z ⊆ Z₂)
    (hp : ∀ i ∈ Z,u₀ i ≤ y₀ i)
    (he : Promotes g f Z₂ q q' u₀ (allowanceRate y₀) (lamp.radius*t) k) :
    h.tollOf q' K ≤ st.tollOf q K+c+lamp.error*t*A.card+
       2*prec*(∑ i ∈ Z,y₀ i)-∑ i ∈ Z,u₀ i := by
  obtain ⟨I,hI,ho,hc⟩ := field.organized s h hu hbound hf hk hsub
  have h1 := ho.total st hf hk hx he
  have h2 := net_moved hI (fun _ hi => (field.weight _ hi).1.le) hp hc
  have h3 : ((g.labelsOf K A).card:ℚ) ≤ 2*(A.card:ℚ) := by
    exact_mod_cast g.strand_count field.geometry.forest field.geometry.seen
  have h4 := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ 4*(lamp.radius*t) from mul_nonneg (by norm_num) (mul_pos lamp.radius_pos field.positive).le)
  unfold Gauge.error
  linarith only [h1,h2,h4]

theorem Surface.turn (field : g.Surface f y₀ Z K A t R₀ β lamp)
    (h : g.Posts K A) (st : g.Posts F X) (hf : g.forest F)
    (heq : F=K ∪ pkg.body) (hd : Disjoint K pkg.body)
    (hx : h.ends ⊆ X) (hb : pkg.marks ⊆ X) (hu : U ⊆ g.sites K A)
    (hfit : g.Fits pkg (tips Z) (g.endsAt f) (twice y₀) lamp.walk)
    (hup : g.linkedUp pkg (tips Z) (g.endsAt f) U (lamp.lift*t))
    (hbound : β*lamp.density ≤ k) (hsub : Z ⊆ Z₂)
    (hp : ∀ i ∈ Z,u₀ i ≤ y₀ i)
    (he : Promotes g f Z₂ q q' u₀ (allowanceRate y₀) (lamp.radius*t) k) :
    h.tollOf q' K ≤ st.tollOf q F+Cfg.phys*g.fare pkg.legs+lamp.error*t*A.card+
       2*prec*(∑ i ∈ Z,y₀ i)-∑ i ∈ Z,u₀ i := by
  subst F
  obtain ⟨s⟩ := Stops.build st he.prior hf hfit hup subset_union_right hb
  have h1 := field.remove h st hf subset_union_left hx hu s hbound hsub hp he
  have h2 : st.tollOf q (K ∪ pkg.body) = st.tollOf q K+st.tollOf q pkg.body :=
    sum_union hd
  linarith only [h1,h2]

end
end R65.Supply.Net

/- RateTower -/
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

variable {lamp : Gauge} {h : g.Posts K A} {β β₀ : ℚ}

variable {γ : ℚ} {levels L₁ L₂ : Finset ℚ} {Q₀ : Rack V E} {X₀ : Finset V} {root : Finset E}
    {mapQ : ℚ → V → V → ℚ} {pr : V × V → ℚ} {T₀ : ℚ} {A₁ : Finset D}


structure Tower (g : Net V E D) (f : ι → Pouch D) (y₀ b₀ u₀ : ι → ℚ) (Z : Finset ι)
    (levels : Finset ℚ) (lamp : Gauge) (γ β : ℚ) (mapQ : ℚ → V → V → ℚ) : Prop where
  scale : SideScale Z y₀ b₀ levels γ
  paid : ∀ i ∈ Z,u₀ i ≤ y₀ i
  near : ∀ i ∈ Z,∀ x z : Arm,g.within (g.endsAt f (i,x)) (g.endsAt f (i,z)) (lamp.M*y₀ i)
  large : 0 ≤ β
  ratio : ∀ i ∈ Z,b₀ i ≤ β*y₀ i
  space : ∀ t ∈ levels,10*before levels t ≤ t
  spare : 88*packSize*lamp.error*γ ≤ prec
  zero : Ruler g (mapQ 0)
  moves : ∀ t ∈ levels,∃ k : ℕ,β*lamp.density ≤ k ∧ ∃ S ⊇ binAt b₀ Z t,
    Promotes g f S (mapQ (before levels t)) (mapQ t) u₀
      (allowanceRate y₀) (lamp.radius*t) k

theorem power_mono (hκ : 0 ≤ t) : Monotone (powerLoad t) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [powerLoad]
  have := powload_nn hκ n
  have := pack_pos
  have he : 0 < prec := prec_pos
  exact le_add_of_nonneg_right (by positivity)

theorem inflation_mono (hκ : 0 ≤ t) (hM : 0 ≤ M₀) :
    Monotone (inflation t M₀) := fun _ _ he =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (add_nonneg hM hκ)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem sight_nn (g : Net V E D) (K : Finset E) (A : Finset V) (c : ℚ) (hd : 0 ≤ d) :
    0 ≤ g.sightBill K A c d := sum_nonneg fun _ _ => le_min (g.nn _) hd

namespace Tower
variable (P₀ : g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ)
include P₀

theorem restrict (hs : Z₁ ⊆ Z) :
    g.Tower f y₀ b₀ u₀ Z₁ levels lamp γ β mapQ := by
  refine ⟨P₀.scale.subscale hs,fun _ hi => P₀.paid _ (hs hi),fun _ hi => P₀.near _ (hs hi),
    P₀.large,fun _ hi => P₀.ratio _ (hs hi),P₀.space,P₀.spare,P₀.zero,?_⟩
  intro t ht
  obtain ⟨k,hk,S,hS,hp⟩ := P₀.moves _ ht
  exact ⟨k,hk,S,(filter_subset_filter _ hs).trans hS,hp⟩

theorem last : Ruler g (mapQ (peak id levels)) := by
  have h : peak id levels ∈ insert 0 (levels.image id) := max'_mem _ _
  simp only [image_id,mem_insert] at h
  rcases h with h|h
  · rw [h];exact P₀.zero
  obtain ⟨_,_,_,_,hp⟩ := P₀.moves _ h
  exact hp.next

theorem screen (hd : g.Density root levels Q₀ Z f y₀ b₀ lamp.M lamp.walk n)
    (hn : n ≤ lamp.N) (ht : t ∈ levels)
    (hR : lamp.spread*(peak id levels) ≤ R₀)
    (hg : g.Guard (raw root (aboveAt levels t) Q₀) A lamp.D R₀) :
    g.Surface f y₀ (binAt b₀ Z t) (raw root (aboveAt levels t) Q₀) A t R₀ β lamp := by
  have ht₀ := P₀.scale.active _ ht
  have hm := (mul_pos lamp.dist ht₀).le
  refine ⟨hg,ht₀,(mul_le_mul_of_nonneg_left (le_peak id ht) lamp.spread_pos.le).trans hR,
    P₀.large,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,he⟩ := bin_iff.mp hi
    exact ⟨P₀.scale.positive _ h₁,he.ge.trans (P₀.ratio _ h₁)⟩
  · intro i hi
    obtain ⟨h₁,he⟩ := bin_iff.mp hi
    intro x z
    exact (P₀.near _ h₁ x z).mono
      (mul_le_mul_of_nonneg_left ((P₀.scale.covers _ h₁).trans_eq he) lamp.dist.le)
  intro S hs U c hc
  have him : S ⊆ g.here f Z b₀ t U c := fun i hi => mem_filter.mpr
    ⟨(bin_iff.mp (hs hi)).1,(bin_iff.mp (hs hi)).2.le,hc _ hi⟩
  apply (sum_le_sum_of_subset_of_nonneg him (fun _ hh _ =>
    (P₀.scale.positive _ (mem_filter.mp hh).1).le)).trans
  apply (hd _ ht U c).trans
  apply mul_le_mul (power_mono lamp.walk_pos.le hn) _ (sight_nn _ _ _ _ hm) lamp.force_nn
  exact sight_mono (Subset.refl _) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (inflation_mono lamp.walk_pos.le lamp.dist.le hn) ht₀.le)) hm
end Tower

end
end R65.Supply.Net

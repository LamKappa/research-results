import RP.SF165.Supply.Movement

/-! One order returns one published price on each reachable pair. -/

/- CloseCount -/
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


namespace Tower
variable (P₀ : g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ)
include P₀


theorem budget (_ht : t ∈ levels) :
    88*packSize*lamp.error*before levels t*((binAt b₀ Z t).card:ℚ)
      ≤ prec*∑ i ∈ binAt b₀ Z t,y₀ i := by
  rw [mul_comm (88*packSize*lamp.error*_),←nsmul_eq_mul,←sum_const,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨h₁,he⟩ := bin_iff.mp hi
  have h0 := lamp.error_pos
  have hw := pack_pos
  have h2 : before levels t ≤ γ*y₀ i := he ▸ P₀.scale.left h₁
  exact (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 88*packSize*lamp.error by positivity)).trans
    (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right P₀.spare (P₀.scale.positive _ h₁).le)

theorem telescope (ht : t ∈ levels) (hx : X.card ≤ 5*A.card+44*((binAt b₀ Z t).card*Grades.width)) :
    2*lamp.error*before levels t*X.card+lamp.error*t*A.card ≤
      2*lamp.error*t*A.card + prec*∑ i ∈ binAt b₀ Z t,y₀ i := by
  have h0 := before_nn levels t
  have h1 := lamp.error_pos
  have hx' : (X.card:ℚ) ≤ 5*(A.card:ℚ)+44*(((binAt b₀ Z t).card:ℚ)*packSize) := by unfold packSize;exact_mod_cast hx
  have h2 := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*lamp.error*before levels t by positivity)
  have h3 := mul_le_mul_of_nonneg_right (P₀.space t ht)
    (show 0 ≤ lamp.error*(A.card:ℚ) by positivity)
  linarith only [P₀.budget ht,h2,h3]

omit P₀ in
omit [Fintype V] [Fintype E] in
theorem smaller_prev (ht : t ∈ levels) (hK : g.Stack root X₀ levels Q₀ D₀ R₀)
    (hA : postsAt X₀ (aboveAt levels t) Q₀ ⊆ A) :
    g.Guard (raw root (aboveAt levels t) Q₀) A D₀ R₀ ∧
    Disjoint (raw root (aboveAt levels t) Q₀) (Q₀ t).body ∧
    raw root (atLeast levels t) Q₀ = raw root (aboveAt levels t) Q₀ ∪ (Q₀ t).body ∧
    g.highSites root X₀ levels Q₀ t ⊆ g.sites (raw root (aboveAt levels t) Q₀) A := by
  have hs : aboveAt levels t ⊆ levels.erase t := fun _ hi =>
    mem_erase.mpr ⟨(mem_filter.mp hi).2.ne',(mem_filter.mp hi).1⟩
  have he : atLeast levels t = insert t (aboveAt levels t) := by
    ext u; simp only [aboveAt,atLeast,mem_filter,mem_insert]; grind
  exact ⟨(hK.control _ (filter_subset _ _)).more hA,
    (hK.free t ht).symm.mono_left (raw_mono hs),by rw [he,take_band (by simp [aboveAt])],
    union_subset_union (Subset.refl _) (subset_union_left.trans hA)⟩

omit P₀ in
omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem add_marks (_ht : t ∈ levels)
    (hA : postsAt X₀ (aboveAt levels t) Q₀ ⊆ A) (B : Finset V) :
    postsAt X₀ (atLeast levels t) Q₀ ⊆ A ∪ B ∪ (Q₀ t).marks := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (mem_union_left _ (hA (mem_union_left _ hx)))
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp hx
  obtain ⟨hi,h₁⟩ := mem_filter.mp hu
  rcases h₁.eq_or_lt with he|he
  · exact mem_union_right _ (he.symm ▸ h)
  exact mem_union_left _ (mem_union_left _ (hA (mem_union_right _
    (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hi,he⟩,h⟩))))

end Tower

end
end R65.Supply.Net

/- LayerStep -/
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


def increment (g : Net V E D) (Q₀ : Rack V E) (Z : Finset ι) (y₀ b₀ u₀ : ι → ℚ) (t : ℚ) :=
  Cfg.phys*g.fare (Q₀ t).legs +
  3*prec*(∑ i ∈ binAt b₀ Z t,y₀ i) - ∑ i ∈ binAt b₀ Z t,u₀ i

def CappedAt (g : Net V E D) (root : Finset E) (X₀ : Finset V) (Q₀ : Rack V E)
    (L : Finset ℚ) (q : V → V → ℚ) (r d : ℚ) :=
  ∀ A,postsAt X₀ L Q₀ ⊆ A → ∀ st : g.Posts (raw root L Q₀) A,
    st.tollOf q (raw root L Q₀) ≤ d+r*A.card

structure LadderInput (g : Net V E D) (f : ι → Pouch D) (y₀ b₀ : ι → ℚ) (Z : Finset ι)
    (levels : Finset ℚ) (lamp : Gauge) (root : Finset E) (X₀ : Finset V)
    (R₀ : ℚ) (Q₀ : Rack V E) (n : ℕ) : Prop where
  built : g.Woven root X₀ levels Q₀ (tips Z) (g.endsAt f) (twice y₀) (twice b₀)
    lamp.D R₀ lamp.walk prec n
  spread : lamp.spread*peak id levels ≤ R₀
  localTime : n ≤ lamp.N
  density : g.Density root levels Q₀ Z f y₀ b₀ lamp.M lamp.walk n

namespace LadderInput
variable (i₁ : g.LadderInput f y₀ b₀ Z levels lamp root X₀ R₀ Q₀ n)
include i₁

omit [DecidableEq ι] in
theorem group (ht : t ∈ levels) :
    g.Fits (Q₀ t) (tips (binAt b₀ Z t)) (g.endsAt f) (twice y₀) lamp.walk := by
  have h := Fabric.fits i₁.built _ ht
  rw [tips_bin] at h
  exact h

omit [DecidableEq ι] in
theorem links (ht : t ∈ levels) (ht₀ : 0 ≤ t) :
    g.linkedUp (Q₀ t) (tips (binAt b₀ Z t)) (g.endsAt f) (g.highSites root X₀ levels Q₀ t)
      (lamp.lift*t) := by
  have h := Fabric.reached i₁.built _ ht
  rw [tips_bin] at h
  apply h.more (Subset.refl _)
  simp only [distancePay,notMem_empty,ite_false,add_zero,Gauge.lift]
  rw [mul_right_comm]
  have := lamp.walk_pos
  have he : 0 < prec := prec_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr i₁.localTime) (add_nonneg this.le he.le)) ht₀

omit [DecidableEq ι] in
theorem stage_size (ht : t ∈ levels) (hA : postsAt X₀ (aboveAt levels t) Q₀ ⊆ A)
    (heads : g.Posts (raw root (aboveAt levels t) Q₀) A) :
    (A ∪ heads.ends ∪ (Q₀ t).marks).card ≤
     5*A.card+44*((binAt b₀ Z t).card*Grades.width) := by
  have h1 := (i₁.group ht).size
  rw [tips,card_product,card_univ,show Fintype.card Arm=Grades.width*2 from
       by rw [Fintype.card_prod,width_size,Fintype.card_bool],←Nat.mul_assoc] at h1
  have hg := (Tower.smaller_prev ht (Fabric.stack i₁.built) hA).1
  exact (card_union_le ..).trans (Nat.add_le_add (heads.centers_size hg) (h1.trans_eq (by ring)))
end LadderInput

end
end R65.Supply.Net

/- SingleLayer -/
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


namespace Tower
variable (P₀ : g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ)
include P₀
variable (i₁ : g.LadderInput f y₀ b₀ Z levels lamp root X₀ R₀ Q₀ n)
include i₁

theorem once [Nonempty V] (ht : t ∈ levels)
    (hp : g.CappedAt root X₀ Q₀ (atLeast levels t) (mapQ (before levels t))
      (2*lamp.error*before levels t) d) :
    g.CappedAt root X₀ Q₀ (aboveAt levels t) (mapQ t)
      (2*lamp.error*t) (d+increment g Q₀ Z y₀ b₀ u₀ t) := by
  intro A hA heads
  let X := A ∪ heads.ends ∪ (Q₀ t).marks
  have hX : postsAt X₀ (atLeast levels t) Q₀ ⊆ X := add_marks ht hA heads.ends
  have hstack := Fabric.stack i₁.built
  have hu := (hstack.control (atLeast levels t) (filter_subset _ _)).more hX
  obtain ⟨hg,hd,he,hs⟩ := smaller_prev ht hstack hA
  obtain ⟨k,hk,S,hS,h₁⟩ := P₀.moves _ ht
  obtain ⟨st⟩ := g.posts_exist hu.forest hu.seen
  have h₂ := P₀.screen i₁.density i₁.localTime ht i₁.spread hg
  have h₃ := h₂.turn heads st hu.forest he hd (subset_union_right.trans subset_union_left)
    subset_union_right hs (i₁.group ht) (i₁.links ht h₂.positive.le)
    hk hS (fun _ hi => P₀.paid _ (bin_iff.mp hi).1) h₁
  have hc := hp X hX st
  have hsize := P₀.telescope ht (i₁.stage_size ht hA heads)
  unfold increment
  linarith only [h₃,hc,hsize]

omit i₁ in
theorem base_layer :
    g.Guard (raw root levels Q₀) (postsAt X₀ levels Q₀) lamp.D R₀ →
    g.CappedAt root X₀ Q₀ levels (mapQ 0) 0 (Cfg.phys*g.bill (raw root levels Q₀)) := by
  intro hg A _ st
  rw [zero_mul,add_zero]
  exact first_price st hg.forest P₀.zero

theorem down [Nonempty V] (hs : L₁ ⊆ levels)
    (hd : ∀ x ∈ L₁,∀ y ∈ levels,y < x → y ∈ L₁) :
    g.CappedAt root X₀ Q₀ (levels \ L₁) (mapQ (peak id L₁))
      (2*lamp.error*peak id L₁)
      (Cfg.phys*g.bill (raw root levels Q₀)+∑ t ∈ L₁,increment g Q₀ Z y₀ b₀ u₀ t) := by
  induction L₁ using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · subst S
      rw [sdiff_empty,sum_empty,add_zero,show peak id (∅ : Finset ℚ)=0 by simp [peak],mul_zero]
      exact P₀.base_layer ((Fabric.stack i₁.built).control _ (Subset.refl _))
    let t := S.max' hn
    have ht : t ∈ S := max'_mem _ _
    have hsub := hs ht
    have hst : peak id S=t := by
      apply le_antisymm
      · exact peak_le (P₀.scale.active _ hsub).le (fun _ h => S.le_max' _ h)
      exact le_peak id ht
    have he : S.erase t=levelsBelow levels t := by
      ext u
      rw [mem_erase,levelsBelow,mem_filter]
      exact ⟨fun h => ⟨hs h.2,lt_of_le_of_ne (S.le_max' _ h.2) h.1⟩,
        fun h => ⟨h.2.ne,hd t ht u h.1 h.2⟩⟩
    have h1 : levels \ levelsBelow levels t = atLeast levels t := by
      ext x;simp only [levelsBelow,atLeast,mem_filter,mem_sdiff];grind
    have h2 : levels \ S = aboveAt levels t := by
      ext u
      rw [mem_sdiff,aboveAt,mem_filter]
      exact ⟨fun h => ⟨h.1,lt_of_not_ge (fun hl => h.2
        (hl.eq_or_lt.elim (fun he => he.symm ▸ ht) (hd _ ht _ h.1)))⟩,
        fun h => ⟨h.1,fun hu => h.2.not_ge (S.le_max' _ hu)⟩⟩
    have hv := ih (levelsBelow levels t) (he ▸ erase_ssubset ht) (filter_subset _ _)
      (fun a ha b hb hh => mem_filter.mpr ⟨hb,hh.trans (mem_filter.mp ha).2⟩)
    rw [h1] at hv
    rw [h2,hst,←sum_erase_add _ _ ht,he,←add_assoc]
    exact P₀.once i₁ hsub hv

end Tower

end
end R65.Supply.Net

/- RootService -/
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


def Published (g : Net V E D) (q : V → V → ℚ) (pr : V × V → ℚ) (d : ℚ) :=
  ∀ e : V × V,g.walk univ e.1 e.2 → pr e ≤ q e.1 e.2 + d

theorem Posts.root_job (st : g.Posts F X)
    (hf : g.forest F) (hc : g.coversEdges F X)
    (hs : g.onNames A₁ F) (hx : g.important A₁ ⊆ X)
    (hp : Ruler g q) (hd : 0 ≤ d) (hu : g.Published q pr d) :
    g.Job pr A₁ (2*X.card) (st.tollOf q F+2*(X.card:ℚ)*d) := by
  have hs' := st.jobs_supply F
  have h1 := st.jobs_count hf hc F
  refine ⟨st.jobs F,⟨hs',h1,?_⟩,?_⟩
  · have he := sum_le_sum (s:=st.jobs F) (fun _ h => hu _ (hs' _ h))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
    exact he.trans (add_le_add (amount_tasks st hp F)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hd))
  intro i hi
  obtain ⟨h₁,h₂⟩ := g.important_ends hi
  exact st.all_jobs hf (hx h₁) (hx h₂) (hs i hi) (Subset.refl _)

namespace Tower
variable (P₀ : g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ)
include P₀

theorem increments (Q₀ : Rack V E) :
    ∑ t ∈ levels,increment g Q₀ Z y₀ b₀ u₀ t =
      Cfg.phys*g.hooksBill levels Q₀+3*prec*(∑ i ∈ Z,y₀ i) - ∑ i ∈ Z,u₀ i := by
  unfold increment hooksBill
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,P₀.scale.weight_bins,
    P₀.scale.weight_bins]

theorem root_jobs [Nonempty V]
    (i₁ : g.LadderInput f y₀ b₀ Z levels lamp root (g.important A₁) R₀ Q₀ n)
    (hr : g.onNames A₁ root)
    (hpr : g.Published (mapQ (peak id levels)) pr (4*(lamp.radius*peak id levels))) :
    g.Job pr A₁ (2*(g.important A₁).card)
      (Cfg.phys*(g.bill (raw root levels Q₀)+g.hooksBill levels Q₀)-
        (∑ i ∈ Z,u₀ i)+3*prec*(∑ i ∈ Z,y₀ i) +
          (2*lamp.error+8*lamp.radius)*peak id levels*(g.important A₁).card) := by
  have hv := P₀.down i₁ (Subset.refl _) (fun _ _ _ h _ => h)
  rw [sdiff_self, P₀.increments] at hv
  have h0 := (Fabric.stack i₁.built).control ∅ (empty_subset _)
  unfold CappedAt at hv
  have hb : (⊥ : Finset ℚ)=∅ := rfl
  rw [hb] at hv
  have h1 : raw root ∅ Q₀=root := by simp [raw]
  have h2 : postsAt (g.important A₁) ∅ Q₀=g.important A₁ := by simp [postsAt]
  rw [h1,h2] at h0 hv
  obtain ⟨st⟩ := g.posts_exist h0.forest h0.seen
  have ha := hv _ (Subset.refl _) st
  have he := R65.Supply.Net.Posts.root_job st h0.forest h0.seen hr (Subset.refl _) P₀.last
    (mul_nonneg (by norm_num) (mul_nonneg lamp.radius_pos.le (peak_nn _ _))) hpr
  refine he.relax (Subset.refl _) le_rfl ?_
  linarith only [ha]
end Tower

end
end R65.Supply.Net

/- FullSum -/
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


variable {Ω : ℕ} [DecidableEq D]

def zoneCount (l : Gauge) := 2*l.error+8*l.radius

theorem zone_nn (l : Gauge) : 0 ≤ zoneCount l :=
  add_nonneg (mul_nonneg (by norm_num) l.error_pos.le) (mul_nonneg (by norm_num) l.radius_pos.le)

structure Sized (lamp : Gauge) (n Ω : ℕ) (γ : ℚ) : Prop where
  cut : Source.TrimRule lamp.D lamp.M γ lamp.spread n lamp.N Ω (4*(n+Ω^lamp.N*Grades.width))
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
    (hw : Sized lamp n Ω γ) (hA : A₁.card ≤ n+Ω^lamp.N*Grades.width)
    {u : ℚ} (hpeak : peak id levels ≤ u/Ω)
    (hX : u*(g.important A₁).card ≤ 2*((n:ℚ)+1)*T₀)
    (hT : ∑ i ∈ Z, y₀ i ≤ T₀)
    (hpr : g.Published (mapQ (peak id levels)) pr (4*(lamp.radius*peak id levels)))
    (hg : Source.Drawing g f y₀ b₀ Z A₁ levels lamp.M lamp.D (lamp.spread*(u/Ω)) lamp.N root Q₀) :
    g.Job pr A₁ (4*(n+Ω^lamp.N*Grades.width)) (Source.netDebit u₀ T₀ root levels Q₀ Z g) := by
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

end
end R65.Supply.Net

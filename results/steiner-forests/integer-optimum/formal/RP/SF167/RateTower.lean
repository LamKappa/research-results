import RP.SF167.ReplaceStrip
import RP.SF167.PriceNeed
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
end R67.Net

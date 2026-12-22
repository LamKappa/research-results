import RP.SF167.ChainFill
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
variable (s : g.Stops f Z U X q t c) (st : g.Posts F X)

def cellFor (I : Finset ι) (f : ι → Finset (V × V)) (W : Finset (V × V)) :=
  I.filter fun i => f i=W

structure Ordered (s : g.Stops f Z U X q t c) (F : Finset E) (heads : g.Posts K A)
    (I S : Finset ι) (k : ℕ) (r : ℚ) (group : ι → Finset (V × V)) : Prop where
  existsAt : ∀ i ∈ I,group i ∈ g.labelsOf K A
  ordered : ∀ W ∈ g.labelsOf K A,s.InOrder (heads.head W) (heads.tail W) (cellFor I group W) S F k r
  distinct : ∀ W ∈ g.labelsOf K A,∀ W' ∈ g.labelsOf K A,W≠W' →
    Disjoint (s.yards (cellFor I group W)) (s.yards (cellFor I group W'))

variable {heads : g.Posts K A} {group : ι → Finset (V × V)}
    {s : g.Stops f Z U X q t c}
namespace Ordered
variable (h : s.Ordered F heads Z₁ Z₂ k b₁ group)
include h

theorem along (hf : g.forest F) (hk : K ⊆ F) (hx : heads.ends ⊆ X)
    (hp : Promotes g f Z₂ q q' u₀ tax b₁ k) (hw : W₁ ∈ g.labelsOf K A) :
    q' (heads.head W₁) (heads.tail W₁) ≤
      st.tollOf q (g.strand K A W₁) + s.allowance (cellFor Z₁ group W₁) +
        discount u₀ tax (cellFor Z₁ group W₁) + 4*b₁ := by
  have h₀ := heads.ready W₁ hw
  obtain ⟨h₁,h₂⟩ := heads.start_stop hw
  rw [heads.line _ hw,g.sub_path_eq hf h₀ hk]
  exact hp.lower _ _ _ _ (s.fill st hf hp.prior (g.lift_walk h₀ hk) (hx h₁) (hx h₂)
    (h.ordered _ hw) _ _)

theorem combined (hq : Ruler g q) :
    ∑ W ∈ g.labelsOf K A,s.allowance (cellFor Z₁ group W) ≤ c := by
  have hd : (↑(g.labelsOf K A) : Set (Finset (V × V))).PairwiseDisjoint
      (fun W => s.yards (cellFor Z₁ group W)) :=
    fun _ hw _ hw' he => h.distinct _ hw _ hw' he
  unfold allowance
  rw [←sum_biUnion hd]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => show 0 ≤ s.side _ from hq.nonnegative _)).trans s.total

theorem total (hf : g.forest F) (hk : K ⊆ F) (hx : heads.ends ⊆ X)
    (hp : Promotes g f Z₂ q q' u₀ tax b₁ k) :
    heads.tollOf q' K ≤ st.tollOf q K + c + discount u₀ tax Z₁ +
      (g.labelsOf K A).card*(4*b₁) := by
  rw [heads.total_toll]
  have he : ∑ W ∈ g.labelsOf K A,discount u₀ tax (cellFor Z₁ group W)= discount u₀ tax Z₁ :=
    sum_fiberwise_of_maps_to (s:=Z₁) h.existsAt (fun i => tax i-u₀ i)
  have hs := sum_le_sum fun _ hw => h.along st hf hk hx hp hw
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,he,Posts.tollOf,g.strand_sum] at hs
  exact hs.trans (add_le_add (add_le_add (add_le_add le_rfl (h.combined hp.prior)) le_rfl) le_rfl)

end Ordered

end Stops

end
end R67.Net

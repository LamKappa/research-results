import RP.SF85.CloseCount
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


def increment (g : Net V E D) (Q₀ : Rack V E) (Z : Finset ι) (y₀ b₀ u₀ : ι → ℚ) (t : ℚ) :=
  R85.p*g.fare (Q₀ t).legs +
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
     5*A.card+44*((binAt b₀ Z t).card*Sweep.width) := by
  have h1 := (i₁.group ht).size
  rw [tips,card_product,card_univ,show Fintype.card Arm=Sweep.width*2 from
       by rw [Fintype.card_prod,width_size,Fintype.card_bool],←Nat.mul_assoc] at h1
  have hg := (Tower.smaller_prev ht (Fabric.stack i₁.built) hA).1
  exact (card_union_le ..).trans (Nat.add_le_add (heads.centers_size hg) (h1.trans_eq (by ring)))
end LadderInput

end
end R85.Net


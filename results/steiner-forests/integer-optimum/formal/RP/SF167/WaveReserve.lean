import RP.SF167.ShellPlan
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

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}


def ReadyAt (F : Finset E) (U : Finset V) (Z : Finset ι) (r : ι → V) (y b₀ : ι → ℚ)
    (D₀ κ R : ℚ) (cost : ℚ → ℚ) (t : ℚ) :=
  ∀ L, U ⊆ L → ∃ W : Deployment g (binAt b₀ Z t) r L (fun i => κ*y i) D₀ R,
    D₀*(g.bill (W.frame \ F)+g.fare W.hooks) ≤ cost t

def reserve (F C : Finset E) (U : Finset V) (Z : Finset ι) (y b₀ : ι → ℚ)
    (levels : Finset ℚ) (hD : 1 ≤ D₀) (κ t : ℚ) :=
  2*((g.boosted F D₀ hD).bill (g.shellFor (F ∪ C) U levels κ t)+∑ i ∈ binAt b₀ Z t,y i)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq ι] in
theorem reserve_total (h₀ : 0 ≤ κ) (hD : 1 ≤ D₀) (hs : SideScale Z y b₀ levels γ)
    (hh : D₀*g.bill C ≤ g.bill F) (U : Finset V) :
    (∑ t ∈ levels,g.reserve F C U Z y b₀ levels hD κ t) ≤ 4*g.bill F+2*∑ i ∈ Z,y i := by
  unfold reserve
  rw [←mul_sum,sum_add_distrib,hs.weight_bins]
  have hp := g.shell_price (levels:=levels) (F ∪ C) U h₀ (g.boosted F D₀ hD)
  have h1 := (g.boosted F D₀ hD).union_le F C
  rw [g.raised_same (Subset.refl _)] at h1
  linarith only [hp,h1,(g.raised_bound C F hD).2.1,hh]

omit [DecidableEq ι] in
theorem wave_reserve [Nonempty V] (R : ℚ)
    (h₀ : 0 ≤ M₀) (hD : 1 ≤ D₀) (hs : SideScale Z y b₀ levels γ)
    (hγ : D₀*(factor D₀*M₀)*γ ≤ 1)
    (hw : ∀ i ∈ Z,g.connectedTo F U (r i))
    (hc : ∀ i ∈ Z,g.nearby U (r i) (M₀*y i)) :
    ∃ w : ℚ → ℚ,(∑ t ∈ levels,w t) ≤ 4*g.bill F+2*∑ i ∈ Z,y i ∧
      ∀ t ∈ levels,g.ReadyAt F U Z r y b₀ D₀ (factor D₀*M₀) R w t := by
  have hκ := mul_nonneg (factor_pos hD).le h₀
  obtain ⟨C,hh,h⟩ := g.light_plan hD (m:=fun i => M₀*y i) hw hc
  simp only [←mul_assoc] at h
  refine ⟨_,g.reserve_total hκ hD hs hh U,?_⟩
  intro t _ L hL
  obtain ⟨K,hk,hb⟩ := g.shell_batch hκ hD hs hγ h F t
  have hU : g.routesTo K ((binAt b₀ Z t).image r) L := by
    intro x hx
    obtain ⟨u,hu,hw⟩ := hk x hx
    exact ⟨u,hL hu,hw⟩
  have hex := g.place R hD hU (r:=r) (Z:=binAt b₀ Z t) (m:=fun i => M₀*y i)
    (fun _ hi => nearby_in (hc _ (bin_iff.mp hi).1) hL le_rfl) F
  rw [show (fun i => factor D₀ * ((fun j => M₀*y j) i)) =
      (fun i => factor D₀*M₀*y i) by funext i; exact (mul_assoc _ _ _).symm] at hex
  obtain ⟨W,hW⟩ := hex
  exact ⟨W,hW.trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

end
end R67.Net

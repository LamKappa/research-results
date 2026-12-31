import RP.SF167.Campaign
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

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}

variable {ids : Finset ι} {J₁ J₂ : Finset ι} {f : ι → Pouch D}
    {bands black : Finset ℚ} {C₀ T₀ : ℚ} {A₁ : Finset D} {ν : ι → E → ℚ}

variable {g} [DecidableEq D] {x₀ : Net.Source g f A₁ ids y M₀ T₀}

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


variable {a₀}

theorem Limits.rate (hl : Limits M₀ D₀ γ N₀) (hr : r₀ < N₀) :
    factor D₀*M₀*((r₀:ℚ)+1)*(2*γ) ≤ prec := by
  have hκ := mul_nonneg (factor_pos hl.boost).le hl.M
  have hγ := hl.gap
  exact le_trans (by gcongr) hl.extra

theorem Record.advance [Nonempty V] (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hl : Limits M₀ D₀ γ N₀) (hr : r₀ < N₀)
    (hs : SideScale Z y b₀ levels γ) (hz : Z ⊆ ids) (hJ : J₁ ⊆ ids) (hprev : Z₁ ⊆ Z)
    (hgo : ¬ a₀.stops J₁ Z Z₁ (raw root levels q)) :
    ∃ q' Z',Z' ⊆ Z ∧ a₀.Record J₁ root X₀ levels b₀ D₀ R (r₀+1) q' Z' := by
  let H := raw root levels q
  let S := a₀.active (J₁ ∪ Z₁) H (Z \ Z₁)
  let L := g.stageSites root X₀ levels q
  let I := J₁ ∪ (Z₁ ∪ S)
  let κ := factor D₀*M₀
  have hκ := mul_nonneg (factor_pos hl.boost).le hl.M
  have hprec : 0 < prec := prec_pos
  have hS : S ⊆ Z \ Z₁ := filter_subset _ _
  have hnew := hS.trans sdiff_subset
  have hI : I ⊆ ids := union_subset hJ ((union_subset hprev hnew).trans hz)
  have hd : Disjoint Z₁ S := disjoint_sdiff_self_right.mono_right hS
  have hprev' : J₁ ∪ Z₁ ⊆ I :=
    union_subset_union (Subset.refl _) subset_union_left
  have hcur : S ⊆ I := subset_union_right.trans subset_union_right
  have hold := hprev'.trans hI
  have hmove (j) (hj : j ∈ tips S) :
      g.connectedTo (a₀.goods I) L (g.endsAt f j) ∧
      g.nearby L (g.endsAt f j) (M₀*twice y j) :=
    a₀.deployed (H:=H) subset_union_left (sdiff_subset.trans hz) hold h.held subset_union_right hj
      hprev' hcur
  have hsc := hs.subscale hnew
  obtain ⟨w,hfee,hw⟩ := g.wave_reserve R hl.M hl.boost hsc.tips hl.first
    (fun i hi => (hmove i hi).1) (fun i hi => (hmove i hi).2)
  obtain ⟨q',hform,_,hup,hpaid⟩ := h.form.finish hsc.tips hκ hprec.le (tips_sep hd)
    (hl.rate hr) (zero_le_one.trans hl.boost) w hw (Subset.refl L)
  rw [←tips_union] at hform
  have hden := a₀.new_density (J₁ ∪ Z₁) hl.M hκ (hs.subscale (show Z \ Z₁ ⊆ Z from sdiff_subset))
    (hs.subscale hprev) (sdiff_subset.trans hz) disjoint_sdiff_self_right
    (Fabric.fits h.form) h.density hup
  refine ⟨q',Z₁ ∪ S,union_subset hprev hnew,?_,hform,hden,?_,?_⟩
  · exact a₀.based_next (sdiff_subset.trans hz) hold h.held hprev' hcur (by rw [union_assoc])
  · have hmono : J₁ ∪ Z₁ ⊆ I := union_subset_union (Subset.refl _) subset_union_left
    have h0 := (g.spill_good (root:=root) (levels:=levels) (q:=q)
      (a₀.grows hmono) (zero_le_one.trans hl.boost)).trans h.paid
    rw [tips_total] at hfee hpaid
    rw [sum_union hd,Nat.cast_add,Nat.cast_one]
    change g.spill root levels q' (a₀.goods I) D₀ ≤ _
    linarith only [hpaid,h0,hfee,a₀.cost I hI,a₀.sum_arms (hnew.trans hz)]
  · rw [sum_union hd,Nat.cast_add,Nat.cast_one]
    have he : prec*T₀ < ∑ i ∈ S,y i := lt_of_not_ge hgo
    linarith only [he,h.clock]

end Source

end
end R67.Net

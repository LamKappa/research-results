import RP.SF85.CampaignStep
namespace R85.Net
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


def Done (J₁ Z : Finset ι) (root : Finset E) (X₀ : Finset V) (levels : Finset ℚ)
    (b₀ : ι → ℚ) (D₀ R : ℚ) (N₀ : ℕ) :=
  ∃ r₀ ≤ N₀,∃ q Z₁,Z₁ ⊆ Z ∧ a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁ ∧
    a₀.stops J₁ Z Z₁ (raw root levels q)

variable {a₀}

theorem Record.heavy (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hl : Limits M₀ D₀ γ N₀) (hz : Z ⊆ ids) (hprev : Z₁ ⊆ Z)
    (hgo : ¬ a₀.stops J₁ Z Z₁ (raw root levels q)) : r₀ < N₀ := by
  by_contra! hh
  have he : 1 ≤ (r₀:ℚ)*prec := hl.age.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hh) prec_pos.le)
  have hT := (le_mul_of_one_le_left a₀.T_pos he).trans h.clock
  let S := a₀.active (J₁ ∪ Z₁) (raw root levels q) (Z \ Z₁)
  have hs : S ⊆ Z \ Z₁ := filter_subset _ _
  have h1 := a₀.sum_le (union_subset (hprev.trans hz) ((hs.trans sdiff_subset).trans hz))
  rw [sum_union (disjoint_sdiff_self_right.mono_right hs)] at h1
  have h2 : prec*T₀ < ∑ i ∈ S,y i := lt_of_not_ge hgo
  linarith only [hT,h1,h2,mul_nonneg (show 0 ≤ prec from prec_pos.le) a₀.T_pos]

theorem Record.until_stop [Nonempty V]
    (hl : Limits M₀ D₀ γ N₀) (hs : SideScale Z y b₀ levels γ) (hz : Z ⊆ ids)
    (hJ : J₁ ⊆ ids) (m : ℕ)
    (h : a₀.Record J₁ root X₀ levels b₀ D₀ R r₀ q Z₁)
    (hprev : Z₁ ⊆ Z) (hr : m+r₀=N₀) :
    a₀.Done J₁ Z root X₀ levels b₀ D₀ R N₀ := by
  induction m generalizing r₀ q Z₁ with
  | zero =>
    exact ⟨r₀,by omega,q,Z₁,hprev,h,by
      by_contra hh;have := h.heavy hl hz hprev hh;omega⟩
  | succ m ih =>
    by_cases he : a₀.stops J₁ Z Z₁ (raw root levels q)
    · exact ⟨r₀,by omega,q,Z₁,hprev,h,he⟩
    obtain ⟨q',S',h',hh⟩ := h.advance hl (by omega) hs hz hJ hprev he
    exact ih hh h' (by omega)

theorem launch [Nonempty V] (a₀ : Source g f A₁ ids y M₀ T₀)
    (hl : Limits M₀ D₀ γ N₀) (hs : SideScale Z y b₀ levels γ) (hz : Z ⊆ ids)
    (hJ : J₁ ⊆ ids) (hb : a₀.based J₁ X₀) (h : g.Guard root X₀ D₀ R)
    (ht : D₀*g.bill (root \ a₀.goods J₁) ≤ 2*T₀) :
    a₀.Done J₁ Z root X₀ levels b₀ D₀ R N₀ :=
  (a₀.first_wave hb h ht levels b₀).until_stop hl hs hz hJ N₀ (empty_subset _) (by omega)

end Source

end
end R85.Net


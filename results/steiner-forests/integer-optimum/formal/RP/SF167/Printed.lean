import RP.SF167.HighGroup
import RP.SF167.CombinedPrice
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


variable {m k n Ω : ℕ} {pr : V × V → ℚ} {u₀ : ι → ℚ} {v₀ : Finset ι → ℚ}
open RootBand

structure TrimRule (D₀ M₀ γ R : ℚ) (n N₀ Ω k : ℕ) : Prop where
  limits : Limits M₀ D₀ γ N₀
  steps : 1 ≤ Ω
  reach : 0 < R
  task : n ≤ k
  small : 4*D₀*R*((n:ℚ)+1) ≤ Ω

structure Printed (g : Net V E D) (f : ι → Pouch D) (y u₀ : ι → ℚ)
    (J₂ : Finset ι) (pr : V × V → ℚ)
    (D₀ M₀ γ R : ℚ) (n N₀ Ω k : ℕ) : Prop where
  price : ∀ v : V × V,g.walk univ v.1 v.2 → pr v ≤ Parcel.direct g v.1 v.2
  cut : ∀ S ⊆ J₂, ∀ u : ℚ,0 < u → (∀ i ∈ S,y i ≤ u/Ω) →
    ∃ Z ⊆ S, (∑ i ∈ S \ Z,y i) ≤ prec*(∑ i ∈ S,y i) ∧
      ∃ b₀ levels,SideScale Z y b₀ levels γ ∧
      ∀ A : Finset D,A.card ≤ n+Ω^N₀*Sweep.width → ∀ T₀ : ℚ,
        (∑ i ∈ Z,y i) ≤ T₀ → u*(g.important A).card ≤ 2*((n:ℚ)+1)*T₀ →
        ∀ Z₁ ⊆ Z,∀ root q,
          Drawing g f y b₀ Z₁ A levels M₀ D₀ (R*(u/Ω)) N₀ root q →
          g.Job pr A k (netDebit u₀ T₀ root levels q Z₁ g)

omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem root_size (ha : A₁.card ≤ n) (hk : Cut ids y T₀ Ω N₀ J₁ Z t)
    (sc : packSize*∑ i ∈ J₁,y i ≤ T₀) (g : Net V E D) (f : ι → Pouch D) :
    (A₁ ∪ Pouch.collected f J₁).card ≤ n+Ω^N₀*Sweep.width ∧
      t*(g.important (A₁ ∪ Pouch.collected f J₁)).card ≤ 2*((n:ℚ)+1)*T₀ := by
  have h₁ := (card_union_le A₁ (Pouch.collected f J₁)).trans (Nat.add_le_add ha (Pouch.elements _ _))
  have h₂ := (g.important_bound (A₁ ∪ Pouch.collected f J₁)).trans (Nat.mul_le_mul_left 2 h₁)
  have h₃ : ((g.important (A₁ ∪ Pouch.collected f J₁)).card:ℚ) ≤ 2*((n:ℚ)+J₁.card*packSize) := by
    unfold packSize
    exact_mod_cast h₂
  have h₄ : packSize*(J₁.card*t) ≤ T₀ := by
    have he := sum_le_sum (s:=J₁) (f:=fun _ => t) (g:=y) hk.heads
    rw [sum_const,nsmul_eq_mul] at he
    exact (mul_le_mul_of_nonneg_left he pack_pos.le).trans sc
  exact ⟨h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk.large) _),by
    linarith only [mul_le_mul_of_nonneg_left h₃ hk.start.le,
      mul_le_mul_of_nonneg_left hk.upper (Nat.cast_nonneg (α:=ℚ) n),h₄]⟩

omit [Fintype V] [DecidableEq V] in
theorem TrimRule.budget (w : TrimRule D₀ M₀ γ R n N₀ Ω k)
    (_ht : 0 < t) (hX : t*X₀.card ≤ 2*((n:ℚ)+1)*T₀)
    (hT : 0 ≤ T₀) : (2*D₀*(R*(t/Ω)))*X₀.card ≤ T₀ := by
  have hΩ : 0 < (Ω:ℚ) := by exact_mod_cast (show 0 < Ω from w.steps)
  have hp := zero_lt_one.trans_le w.limits.boost
  have hd := w.reach
  calc
    _ = 2*D₀*R*(t*X₀.card)/Ω := by ring
    _ ≤ _ := (div_le_iff₀ hΩ).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hX (show 0 ≤ 2*D₀*R by positivity),
        mul_le_mul_of_nonneg_right w.small hT])

end Source

end
end R67.Net

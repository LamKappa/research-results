import RP.SF85.PhysicalMiss
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Sweep

def Posts (v : Board a cfg s₀ τ) : Prop :=
  ∃ c : Policy g P F T,∃ f : Era V E → Finset V → ℚ, v.Captures c f ∧
   k*Y ≤ sumOver g T (v.revenue c f)+ (5000*ε*g.bill F+10*a.lost v.menu)

/- Uniform target for any one response. n is the inverse incidence cutoff,
K is independent of the input, and there is no special graph hypothesis. -/
def Covered (g : Net V E D) (P F : Finset E) (h : History E)
    (Y : ℚ) (T : Finset (Era V E)) (cfg : Setup) :=
  ∀ [_schedule : Precision],∀ a : Scene g P F h Y T,∀ s τ,∀ v : Board a cfg s τ,∀ K : ℕ,
    1≤K → (∀ i ∈ v.menu.enabled,(v.menu.packet i).items.card ≤ K) →
    (1000000:ℚ)*(K:ℚ)*periods^3 ≤ baseRank →
    baseRank ≤ maximum horizonAt → Y ≤ g.bill F → Posts v

def supports (cfg : Setup) :=
  seats ≤ cfg.n ∧ cfg.C.lamp.M=Docket.rangePrice

omit tune in
theorem inverse_cap {m : ℕ} (hm : m < visits) : indexAt m ≤ inv :=
  (maximum_bound id hm).trans (Nat.le_succ _)
omit tune in
theorem seat_cap {m : ℕ} (hm : m < visits) : seatsAt (indexAt m) ≤ seats :=
  (maximum_bound seatsAt hm).trans (Nat.le_succ _)

theorem tier_space {K : ℕ} (hK : 1 ≤ K)
    (hc : (1000000:ℚ)*(K:ℚ)*periods^3 ≤ baseRank) :
    (1000000:ℚ)*K*periods^3*tiny ≤ 1 ∧ tiny ≤ ε ∧
    (4*periods+6)*tiny ≤ ε ∧ 1000*((K:ℚ)+1)*tiny ≤ ε := by
  have hk : (1:ℚ) ≤ K := by exact_mod_cast hK
  have ht : (1000000:ℚ)*K*periods^3*tiny ≤ 1 := by
    rw [tiny,one_div,←div_eq_mul_inv,div_le_iff₀ positive_base,one_mul]
    exact hc
  refine ⟨ht,?_⟩
  have h1 := mul_le_mul_of_nonneg_right hk tiny_pos.le
  norm_num [periods,ε] at ht ⊢
  constructor
  · linarith only [ht,h1]
  constructor <;> linarith only [ht,h1]

theorem price_after [Nonempty V] (v : Board a cfg s₀ τ) (hv : Posts v)
    {K : ℕ} (hK : 1≤K)
    (hc : (1000000:ℚ)*(K:ℚ)*periods^3 ≤ baseRank) :
    k*Y+v.target ≤ 2*R85.u*(g.bill F-g.volume h P) +
      5005*ε*g.bill F + 10*a.lost v.menu := by
  obtain ⟨c,f,hf,hh⟩ := hv
  have ht := v.payoff hf hh
  have h1 := (tier_space hK hc).2.2.1
  unfold Board.allowedLoss at ht
  linarith only [ht,mul_le_mul_of_nonneg_right h1 (g.bill_nn F)]

variable [QCode D] {j₀ : ℕ}

theorem delay_bound (a : Scene g P F h Y T) (hj : j₀ < visits)
    (d : D) {z : Tickets.Page (Mask D) D} (hz : z ∈ sheets g P h (indexAt j₀))
    (i : Mask D) (hi : i ∈ (realList g P h j₀ d z).enabled) :
    g.lastVisit P h i ≤ Sweep.inv*g.publicTime P h i :=
  (Badge.exposure_le a.history (next_positive j₀) ((actual_list a.history hj d hz).2.2.1 hi)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (inverse_cap hj)) (g.public_nn ..))
end Scene
end Season
end Era
end
end R85

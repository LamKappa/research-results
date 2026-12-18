import RP.SF85.SlimDay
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

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)
variable (hs : v.selected J)
include hs


theorem from_else (h₁ : word g U ∉ smallerRows g P F T J) (r : Era V E) :
    -(Rates.R (v.charged (word g U))) ≤ v.thinMove J r (word g U) := by
  have hc : v.outgo (smallerRows g P F T J) (word g U) ≤ 4*v.charged (word g U) := by
    simpa only [Nat.cast_ofNat] using v.outgo_bound (others_size a hs.2.1) (word g U)
  rw [v.thin_else h₁,Rates.R]
  linarith only [mul_le_mul_of_nonneg_left hc Rates.γpos.le]

theorem small_floor (ho : owners g P F (word g U)={J}) (hb : a.basic (word g U))
    (r : Era V E) : N₅-v.anchorFee J (word g U) ≤
      v.gift r U J+v.thinMove J r (word g U) := by
  by_cases h₁ : word g U=finalMask g P F T J
  · rw [v.anchor_value hs r h₁]
    exact (sub_le_self _ (v.fee_range ..).1).trans (show N₅≤k by decide +kernel)
  by_cases hu : word g U ∈ smallerRows g P F T J
  · refine le_trans ?_ (v.born_again hs hu r)
    exact sub_le_sub (by unfold substitute;split;exact le_rfl;exact levels.1) le_rfl
  have ht := v.from_else hs hu r
  rw [v.given_one ho,paidPure,ite_eq_left hb,ite_eq_left hs,ite_eq_right h₁]
  unfold Rates.R at ht
  linarith only [ht,v.width_rate (a.visible hb)]

theorem one_of_many (ho : owners g P F (word g U)={J}) (hb : a.basic (word g U))
    (r : Era V E) : k/3 ≤ v.gift r U J+v.thinMove J r (word g U) := by
  by_cases h₁ : word g U=finalMask g P F T J
  · rw [v.anchor_value hs r h₁];exact (show k/3≤k by decide +kernel)
  by_cases hx : 1<g.x P h (word g U)
  · have ht := v.small_floor hs ho hb r
    rw [v.fee_ne _ _ (v.solitary hs (a.visible hb) hx h₁),sub_zero] at ht
    exact levels.2.2.1.trans ht
  by_cases h₂ : word g U ∈ smallerRows g P F T J
  · have ht := v.born_again hs h₂ r
    rw [substitute,ite_eq_right (fun h => hx h.1)] at ht
    linarith only [ht,(v.fee_range J (word g U)).2,show k/3+Rates.ω*p ≤ N by decide +kernel]
  have ht := v.from_else hs h₂ r
  rw [v.given_one ho,paidPure,ite_eq_left hb,ite_eq_left hs,ite_eq_right h₁]
  unfold Rates.R at ht
  linarith only [ht,(v.small_nonpriority (a.visible hb) hx).2,(v.fee_range J (word g U)).2]

omit hs in
theorem two_anchor_costs (r : Era V E) :
    (∑ U ∈ traffic g P F r J,v.anchorFee J (word g U)) ≤ 2*(Rates.ω*p) := by
  let A := (traffic g P F r J).filter fun U => word g U (v.anchor J)≠0
  have hsub : A ⊆ positions g r (v.anchor J) := by
    intro U hu
    obtain ⟨hu,hd⟩ := mem_filter.mp hu
    exact ((on_row (mem_filter.mp hu).1).mp hd).2
  have h₂ : A.card ≤ 2 := (card_le_card hsub).trans (card_le_two ..)
  unfold anchorFee
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) (mul_nonneg Rates.ωpos.le p_pos.le)

end Board
end Scene
end Season
end Era
end
end R85

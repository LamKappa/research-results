import RP.SF85.RemainingTwo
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


theorem special_fee :
    v.anchorFee J (finalMask g P F T J) = Rates.ω*p :=
  ite_eq_left (v.anchor_true hs).2

theorem selective_floor (hr : r ∈ T) (hm : soloNow g P F r J)
    (hn : count g P F r J=3 ∨ count g P F r J=4)
    (hx : occurrences g P F r J (finalMask g P F T J) < 2) (hu : U ∈ traffic g P F r J) :
    N+(if word g U=finalMask g P F T J then k+Rates.ω*p-N else 0)
       -v.anchorFee J (word g U) ≤ v.gift r U J+v.thinMove J r (word g U) := by
  split
  next hi => rw [v.anchor_value hs r hi,hi,v.special_fee hs];exact le_of_eq (by ring)
  next hi =>
    rw [add_zero]
    have hl := v.born_again hs (in_rest a hr hu hm hn hi) r
    rw [substitute,ite_eq_right] at hl
    · exact hl
    rintro ⟨hp,h₂⟩
    exact hx.not_ge (v.repeated_last hs hr hm (seats_of a.clock hr hu).1 (by omega) h₂ hp
      (a.singleton_owner hr hu hm) hi)

theorem small_anchor_day (hr : r ∈ T) (hm : soloNow g P F r J)
    (hn : count g P F r J=3 ∨ count g P F r J=4)
    (hx : occurrences g P F r J (finalMask g P F T J) < 2) :
    0 ≤ v.byDay J (v.thinMove J) r := by
  have ht := sum_le_sum (s:=traffic g P F r J)
    fun U hu => v.selective_floor hs hr hm hn hx hu
  rw [sum_sub_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at ht
  have hv : 4 ≤ count g P F r J + occurrences g P F r J (finalMask g P F T J) := by
    rcases hn with h|h
    · have hh := a.at_least_one hs.2.1 ⟨r,hr,hm,h⟩
      rw [a.at_level hr hm h] at hh
      omega
    omega
  have hv' : (4:ℚ) ≤ count g P F r J + (occurrences g P F r J (finalMask g P F T J):ℚ) :=
    by exact_mod_cast hv
  apply v.sufficient_today
  rw [due_solo hm,add_zero]
  unfold count occurrences each at hv'
  have ha : k+Rates.ω*p-N=N := by decide +kernel
  rw [ha] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hv' (show 0≤N by decide +kernel),
    v.two_anchor_costs (J:=J) r,show 4*N-2*(Rates.ω*p)≥2*k by decide +kernel]

theorem two_special (hr : r ∈ T) (hm : soloNow g P F r J) (h₄ : count g P F r J ≤ 4)
    (hx : 2 ≤ occurrences g P F r J (finalMask g P F T J)) :
    0 ≤ v.byDay J (v.thinMove J) r := by
  have h₁ (U) (hu : U ∈ traffic g P F r J) :
      (if word g U=finalMask g P F T J then k else 0) ≤
        v.gift r U J+v.thinMove J r (word g U) := by
    split
    next h => exact (v.anchor_value hs r h).ge
    have hb := a.singleton_owner hr hu hm
    refine le_trans ?_ (v.small_floor hs hb (a.root_pure hr hu hb (.inr h₄)) r)
    exact sub_nonneg.mpr ((v.fee_range ..).2.trans levels.2.1)
  have hl := sum_le_sum h₁
  rw [←sum_filter,sum_const,nsmul_eq_mul] at hl
  apply v.sufficient_today
  rw [due_solo hm,add_zero]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hx) k_pos.le).trans hl

theorem large_anchor_day (hr : r ∈ T) (hm : soloNow g P F r J)
    (hx : a.regular r J) (hn : 5≤count g P F r J) :
    0 ≤ v.byDay J (v.thinMove J) r := by
  have hl := sum_le_sum (s:=traffic g P F r J) fun U hu =>
    v.small_floor hs (a.singleton_owner hr hu hm)
      (a.root_pure hr hu (a.singleton_owner hr hu hm) (.inl hx)) r
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hl
  have ht : (5:ℚ)≤(traffic g P F r J).card := by exact_mod_cast hn
  apply v.sufficient_today
  rw [due_solo hm,add_zero]
  linarith only [hl,mul_le_mul_of_nonneg_right ht levels.2.2.2.2,
    v.two_anchor_costs (J:=J) r,show 5*N₅-2*(Rates.ω*p)=2*k by decide +kernel]

end Board
end Scene
end Season
end Era
end
end R85

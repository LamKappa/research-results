import RP.SF85.TerminalAccount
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
variable (h₀ : kept g P F T J) (he : ever g P F T J 2) (hs : ¬v.selected J) (hr : r ∈ T)
include h₀ he hs hr


theorem two_location (h₂ : count g P F r J=2)
    (hu : U ∈ traffic g P F r J) :
    localDues a r J+(v.program J).c-
      (if word g U=finalMask g P F T J then v.targetLoss J else 0) ≤
    v.gift r U J+v.payTwo J r (word g U) := by
  have hi := appears_public a.clock hr (mem_filter.mp hu).1
  by_cases hh : (owners g P F (word g U)).card=1
  · have ho := singleton hu hh
    have hm : localDues a r J ≤ k := by
      unfold localDues
      split
      · have hv := due_all (seats_of a.clock hr hu).1
        rw [seat,h₂,Nat.cast_ofNat]
        linarith only [hv]
      exact k_pos.le
    rw [v.plain_gift hr hu hs ho (.inr (by omega)),a.pair_of_two hr hu h₂ ho,
      ite_eq_left rfl,payTwo,targetLoss]
    have hx := v.open_last h₀ he hs r
    dsimp only at hx
    linarith only [hm,hx]
  have hno : word g U≠finalMask g P F T J := fun h =>
    hh (by rw [h,a.final_owner he,card_singleton])
  rw [ite_eq_right hno,sub_zero,v.given_many hh,extraPrice,ite_eq_left h₀,ite_eq_left h₂,
    ite_eq_right hs,payTwo]
  linarith only [v.at_large he hi (v.program J) r,(plan_load (v.program J) (v.charged (word g U))).1]

theorem two_location_sum (hj : J ∈ working g P F r) (h₂ : count g P F r J=2) :
    v.quotaNow J r ≤ v.byDay J (v.payTwo J) r := by
  have ht := sum_le_sum (s:=traffic g P F r J) (fun _ hu => v.two_location h₀ he hs hr h₂ hu)
  rw [sum_sub_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,
    show (traffic g P F r J).card=2 from h₂,Nat.cast_ofNat] at ht
  rw [v.by_day,quotaNow]
  unfold occurrences each
  have hs' := local_all a hj
  rw [sum_const,nsmul_eq_mul,show (traffic g P F r J).card=2 from h₂,Nat.cast_ofNat] at hs'
  linarith only [ht,hs']

theorem individual (hu : U ∈ traffic g P F r J)
    (hm : soloNow g P F r J)
    (hn : count g P F r J=3 ∨ count g P F r J=4) :
    (k+(v.program J).c)/2 +
      (if word g U=finalMask g P F T J then (k+(v.program J).c)/2-v.targetLoss J else 0) ≤
    v.gift r U J+v.payTwo J r (word g U) := by
  rw [v.plain_gift hr hu hs (a.singleton_owner hr hu hm) (.inr (by omega)),payTwo]
  split
  next h =>
    rw [h,targetLoss]
    have hx := v.open_last h₀ he hs r
    dsimp only at hx
    linarith only [hx]
  next h =>
    rw [add_zero]
    exact v.other_slot he (in_rest a hr hu hm hn h) _ _

theorem small_sole (hm : soloNow g P F r J)
    (hn : count g P F r J=3 ∨ count g P F r J=4) :
    v.quotaNow J r ≤ v.byDay J (v.payTwo J) r := by
  have hb := sum_le_sum (s:=traffic g P F r J) (fun _ hu => v.individual h₀ he hs hr hu hm hn)
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hb
  let i := finalMask g P F T J
  have hc : 4 ≤ count g P F r J + occurrences g P F r J i := by
    rcases hn with h|h
    · have hx := a.at_least_one he ⟨r,hr,hm,h⟩
      rw [a.at_level hr hm h] at hx
      unfold i;omega
    omega
  have heq : (4:ℚ) ≤ count g P F r J + (occurrences g P F r J i:ℚ) := by exact_mod_cast hc
  have hx := mul_le_mul_of_nonneg_right heq (add_nonneg k_pos.le (Rates.cpos (v.program J)))
  apply v.sufficient_today
  rw [due_solo hm,quotaNow]
  unfold i occurrences each count at hx
  unfold occurrences each
  linarith only [hx,hb]

end Board
end Scene
end Season
end Era
end
end R85

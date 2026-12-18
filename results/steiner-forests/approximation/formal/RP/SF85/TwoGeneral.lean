import RP.SF85.TwoObligation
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


omit h₀ in
theorem long_sole (hm : soloNow g P F r J)
    (hx : a.regular r J) (hn : 5 ≤ count g P F r J) :
    v.quotaNow J r ≤ v.byDay J (v.payTwo J) r := by
  have h₁ (U) (hu : U ∈ traffic g P F r J) :
      2*(k+(v.program J).c)/5 ≤ v.gift r U J+v.payTwo J r (word g U) := by
    rw [v.plain_gift hr hu hs (a.singleton_owner hr hu hm) (.inl hx)]
    exact v.large_slot he (appears_public a.clock hr (mem_filter.mp hu).1) _ _
  have h₂ := sum_le_sum h₁
  rw [sum_const,nsmul_eq_mul] at h₂
  have h₃ : (5:ℚ) ≤ (traffic g P F r J).card := by exact_mod_cast hn
  refine (v.quota_at_most he _).trans (v.sufficient_today ?_)
  rw [due_solo hm]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (add_nonneg k_pos.le (Rates.cpos (v.program J)))]

theorem crowded (hj : J ∈ working g P F r) (hm : ¬soloNow g P F r J)
    (hx : a.regular r J) (hn : 3 ≤ count g P F r J)
    (hu : U ∈ traffic g P F r J) :
    seat g P F r J+2*(v.program J).c/3 ≤ v.gift r U J+v.payTwo J r (word g U) := by
  have h₁ := appears_public a.clock hr (mem_filter.mp hu).1
  have h₂ := v.at_large he h₁ (v.program J) r
  have h₃ := (plan_load (v.program J) (v.charged (word g U))).2
  unfold payTwo
  by_cases hh : (owners g P F (word g U)).card=1
  · rw [v.plain_gift hr hu hs (singleton hu hh) (.inl hx)]
    linarith only [h₂,h₃,(v.pay_scale h₁).1,three_day hj hm hn]
  have h₄ := a.larger_before hr he (.inl rfl) (by omega)
  rw [v.given_many hh,extraPrice,ite_eq_left h₀,
    ite_eq_right (show count g P F r J≠2 by omega),ite_eq_left h₄,ite_eq_left hx,ite_eq_right hs,
    localDues,ite_eq_left hx]
  linarith only [h₂,h₃]

omit h₀ hs in
theorem short_day (hcap : v.capacity) (hx : ¬a.regular r J)
    (ha : assisted g P F T r J) :
    v.quotaNow J r ≤ v.byDay J (v.payTwo J) r := by
  have hb := v.early_cost hcap ((others_size a he).trans (by decide : 4≤5)) hr J
  have hc := v.early_cost hcap ((card_singleton (finalMask g P F T J)).le.trans
    (by decide : 1≤5)) hr J
  have ht (t : Plan) : -(pad/2) ≤ credits g P F J (v.twoMove J t) r := by
    unfold credits twoMove
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    cases t <;> norm_num [Plan.a,Plan.b] <;> linarith only [hb,hc,pad_nn]
  have hl : ∀ t : Plan,2*t.c ≤ 2 := by intro t;cases t <;> decide +kernel
  refine (v.quota_at_most he r).trans ((hl _).trans ((le_trans ?_ (v.worst_day hx ha _))))
  unfold payTwo
  linarith only [ht (v.program J),hcap.1]

theorem all_days (hcap : v.capacity) (hj : J ∈ working g P F r) :
    v.quotaNow J r ≤ v.byDay J (v.payTwo J) r := by
  have hl := occupied_two (working_iff.mp hj)
  by_cases h₂ : count g P F r J=2
  · exact v.two_location_sum h₀ he hs hr hj h₂
  have hn : 3 ≤ count g P F r J := by omega
  by_cases hx : a.regular r J
  · by_cases hm : soloNow g P F r J
    · by_cases hg : 5 ≤ count g P F r J
      · exact v.long_sole he hs hr hm hx hg
      exact v.small_sole h₀ he hs hr hm (by omega)
    have ho := v.enough_today (f:=v.payTwo J) hj
      (fun _ hu => v.crowded h₀ he hs hr hj hm hx hn hu)
    have hl' : (3:ℚ) ≤ count g P F r J := by exact_mod_cast hn
    exact (v.quota_at_most he r).trans (le_trans (by
      linarith only [mul_le_mul_of_nonneg_right hl' (Rates.cpos (v.program J))]) ho)
  exact v.short_day he hr hcap hx (.inr (a.larger_before hr he (.inl rfl) hn))

omit hr in
theorem two_duration (hcap : v.capacity) : 0 ≤ v.entire J :=
  v.finished he fun _ hr => v.all_days h₀ he hs hr hcap

end Board
end Scene
end Season
end Era
end
end R85

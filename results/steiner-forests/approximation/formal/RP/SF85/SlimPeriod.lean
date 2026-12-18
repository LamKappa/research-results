import RP.SF85.SoloProtection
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


omit hs in
include a in
omit [DecidableEq D] [Fintype E] in
theorem twice_last (hr : r ∈ T) (hm : soloNow g P F r J) (hn : count g P F r J=2) :
    occurrences g P F r J (finalMask g P F T J)=2 := by
  rw [occurrences,each,filter_true_of_mem (fun _ hu =>
    a.pair_of_two hr hu hn (a.singleton_owner hr hu hm))]
  exact hn

theorem slim_sole (hr : r ∈ T) (hj : J ∈ working g P F r) (hm : soloNow g P F r J)
    (hx : a.regular r J) : 0 ≤ v.byDay J (v.thinMove J) r := by
  rcases lt_or_ge (count g P F r J) 5 with h₄|h₅
  · rcases lt_or_ge (occurrences g P F r J (finalMask g P F T J)) 2 with h₀|h₀
    · have h₁ := occupied_two (working_iff.mp hj)
      have hh : count g P F r J ≠ 2 := by
        intro he
        exact h₀.ne (twice_last (a:=a) hr hm he)
      exact v.small_anchor_day hs hr hm (by omega) h₀
    exact v.two_special hs hr hm (by omega) h₀
  exact v.large_anchor_day hs hr hm hx h₅

theorem slim_crowded (hr : r ∈ T) (hj : J ∈ working g P F r)
    (hm : ¬soloNow g P F r J) (hx : a.regular r J ∨ ¬prior g P F T r J)
    (hu : U ∈ traffic g P F r J) :
    localDues a r J ≤ v.gift r U J+v.thinMove J r (word g U) := by
  have h₂ := occupied_two (working_iff.mp hj)
  have h₀ : count g P F r J≠2 → a.regular r J := by
    intro h
    exact hx.resolve_right (not_not.mpr (a.larger_before hr hs.2.1 (.inl rfl) (by omega)))
  by_cases he : (owners g P F (word g U)).card=1
  · have ho := singleton hu he
    by_cases hn : count g P F r J=2
    · rw [v.anchor_value hs r (a.pair_of_two hr hu hn ho),localDues]
      split
      · exact (any_day hj hm).trans (by linarith only [k_pos])
      exact k_pos.le
    rw [localDues,ite_eq_left (h₀ hn)]
    exact (three_day hj hm (by omega)).trans
      (v.one_of_many hs ho (a.root_pure hr hu ho (.inl (h₀ hn))) _)
  have ht : word g U ∉ smallerRows g P F T J :=
    fun h => he (by rw [(other_pure a h).2,card_singleton])
  have h₁ := v.from_else hs ht r
  have h₃ : v.extraPrice r J (word g U)=Rates.R (v.charged (word g U)) := by
    rw [extraPrice,ite_eq_left hs.1,ite_eq_left hs]
    split
    · rfl
    next hn =>
      rw [ite_eq_left (a.larger_before hr hs.2.1 (.inl rfl) (by omega)),ite_eq_left (h₀ hn)]
  rw [v.given_many he,h₃]
  linarith only [h₁]

theorem slim_duration (hcap : v.capacity) : 0 ≤ v.entire J := by
  apply v.daily (v.thin_fair J)
  intro r hr hj
  by_cases hx : a.regular r J
  · by_cases hm : soloNow g P F r J
    · exact v.slim_sole hs hr hj hm hx
    exact v.local_cover hj (fun _ hu => v.slim_crowded hs hr hj hm (.inl hx) hu)
  by_cases ha : assisted g P F T r J
  · exact v.thin_off hs hcap hr hx ha
  exact v.local_cover hj (fun _ hu => v.slim_crowded hs hr hj
    (fun h => ha (.inl h)) (.inr (fun h => ha (.inr h))) hu)

end Board
end Scene
end Season
end Era
end
end R85

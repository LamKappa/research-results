import RP.SF85.PureWindow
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
open Rates (b₀ χ)
variable (w : Family a) (hr : r ∈ T) (hu : U ∈ g.active r.old)

include hr hu


theorem pure_lump (hm : (owners g P F (word g U)).card=1) :
    v.whole r U ≤ v.cashAt w r U + 10*v.missed (word g U) := by
  obtain ⟨J,ho⟩ := card_eq_one.mp hm
  rw [whole,ho,sum_singleton,v.given_one ho]
  by_cases hb : a.basic (word g U)
  · by_cases ha : word g U ∈ v.menu.enabled
    · refine le_trans ?_ (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (v.missed_nn (word g U))))
      rw [paidPure,ite_eq_left hb]
      split
      next hs =>
        split
        next hi => exact v.pure_last w hr hu ho hb hs hi
        exact v.pure_thin w hr hu ho hb ha hs
      next hs => exact v.pure_full w hr hu ho hb ha hs
    exact v.absent_one w hr hu ho hb ha
  rw [paidPure,ite_eq_right hb]
  exact add_nonneg (v.pure_empty w hr hu ⟨ho,hb⟩) (mul_nonneg (by norm_num) (v.missed_nn ..))

theorem charge_core (hm : 2 ≤ (owners g P F (word g U)).card) :
    v.whole r U =
      (∑ J ∈ owners g P F (word g U),v.extraPrice r J (word g U)) +
      if a.normal r U then ∑ J ∈ owners g P F (word g U),seat g P F r J else 0 := by
  have hx (J) (hj : J ∈ owners g P F (word g U)) : v.gift r U J =
      v.extraPrice r J (word g U)+if a.normal r U then seat g P F r J else 0 := by
    have hh := a.regular_group hr (mem_filter.mpr ⟨hu,hj⟩)
    rw [v.given_many (by omega),localDues,hh]
  rw [whole,sum_congr rfl hx,sum_add_distrib]
  by_cases hn : a.normal r U <;> simp [hn]

include a in
omit [DecidableEq D] [Fintype E] in
theorem priority (J : Finset V) (hj : J ∈ owners g P F (word g U)) :
    a.normal r U ↔ a.regular r J := a.regular_group hr (mem_filter.mpr ⟨hu,hj⟩)

theorem reward_core (t : ℚ) (hb : t ≤ v.entitled w v.rule (word g U)) :
    v.net r U + t*s₀ (word g U) ≤ v.cashAt w r U := by
  rw [v.equivalent]
  exact add_le_add (le_add_of_nonneg_right (v.fund_nn hr hu _))
    (mul_le_mul_of_nonneg_right hb (v.prices _ (appears_public a.clock hr hu)).1)

theorem income_nn : v.net r U ≤ v.cashAt w r U :=
  le_trans (by rw [zero_mul,add_zero]) (v.reward_core w hr hu _ (v.given_nn w v.rule _))

theorem common (hn : a.normal r U) :
    b₀-Rates.ω ≤ v.entitled w v.rule (word g U) := by
  rw [entitled,v.normal_share hr hu hn]
  refine le_trans ?_ (le_add_of_nonneg_right (w.bonus_nn _))
  split
  · exact sub_le_self _ Rates.ωpos.le
  exact le_rfl

end Board
end Scene
end Season
end Era
end
end R85

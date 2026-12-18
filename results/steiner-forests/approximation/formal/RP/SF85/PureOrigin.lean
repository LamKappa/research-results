import RP.SF85.OneRow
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


theorem right_nn : 0 ≤ v.entitled w v.rule (word g U)*s₀ (word g U) :=
  mul_nonneg (v.given_nn _ _ _) (v.prices _ (appears_public a.clock hr hu)).1

theorem single_high (hm : (owners g P F (word g U)).card=1)
    (hi : 3 ≤ g.width F (Net.tag U)) : Rates.ω*p ≤ v.net r U := by
  have ht := appears_public a.clock hr hu
  have hv : s₀ (word g U)*v.part (word g U) ≤ R85.J :=
    (mul_le_of_le_one_right (v.prices _ ht).1 (v.quote ht).2.1).trans (v.prices _ ht).2
  exact le_trans (le_trans (show Rates.ω*p ≤ W+Rates.C-R85.J by decide +kernel)
    (sub_le_sub le_rfl hv)) (v.net_three hr hu (by omega) hi)

theorem pure_empty (he : a.early (word g U) J) : 0 ≤ v.cashAt w r U := by
  have hm : (owners g P F (word g U)).card=1 := by rw [he.1,card_singleton]
  have hl := a.wide_edge hr hu
  rw [v.equivalent]
  apply add_nonneg _ (v.right_nn w hr hu)
  by_cases h₁ : g.width F (Net.tag U)=1
  · have h₂ := v.single v.only_anchors hr hu he h₁
    have hv := v.net_one hr hu hm h₁
    unfold part at hv
    linarith only [hv,h₂]
  by_cases h₂ : g.width F (Net.tag U)=2
  · have hv := v.net_two hr hu (by omega) h₂.ge
    unfold part at hv
    linarith only [hv,v.pair v.only_anchors hr hu he h₂]
  exact add_nonneg ((mul_nonneg Rates.ωpos.le p_pos.le).trans
    (v.single_high hr hu hm (by omega))) (v.fund_nn hr hu _)

theorem pure_weak (hm : (owners g P F (word g U)).card=1) :
    -1 ≤ v.cashAt w r U := by
  rw [v.equivalent]
  refine le_trans ?_ ((le_add_of_nonneg_right (v.fund_nn hr hu v.rule)).trans
    (le_add_of_nonneg_right (v.right_nn w hr hu)))
  have ht := appears_public a.clock hr hu
  have h₀ : s₀ (word g U)*v.part (word g U) ≤ R85.J :=
    (mul_le_of_le_one_right (v.prices _ ht).1 (v.quote ht).2.1).trans (v.prices _ ht).2
  have hl := a.wide_edge hr hu
  by_cases h₁ : g.width F (Net.tag U)=1
  · have hx : 0≤(R85.J-s₀ (word g U))*v.part (word g U) :=
      mul_nonneg (sub_nonneg.mpr (v.prices _ ht).2) (v.quote ht).1
    linarith only [hx,v.net_one hr hu hm h₁,show p ≤ 1 by decide +kernel]
  exact le_trans (le_trans (show -1≤W-R85.J by decide +kernel)
    (sub_le_sub le_rfl h₀)) (v.net_two hr hu (by omega) (by omega))

theorem absent_one (ho : owners g P F (word g U)={J})
    (hb : a.basic (word g U)) (ha : word g U ∉ v.menu.enabled) :
    v.paidPure J (word g U) ≤ v.cashAt w r U+10*v.missed (word g U) := by
  have he := v.pure_weak w hr hu (by rw [ho,card_singleton])
  rw [missed,ite_eq_left (And.intro hb ha),paidPure,ite_eq_left hb]
  have hf := (v.fee_range J (word g U)).1
  unfold slimCash normalCash
  simp only [ite_eq_right ha]
  split_ifs <;> linarith only [he,hf,show k≤1 by decide +kernel]

end Board
end Scene
end Season
end Era
end
end R85

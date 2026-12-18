import RP.SF85.PureOrigin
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


omit hr hu in
theorem assessed_price (hb : a.basic i) :
    1-Rates.ω ≤ v.entitled w v.rule i := by
  rw [v.basic_share w hb v.rule]
  split
  · exact sub_le_self _ Rates.ωpos.le
  exact le_rfl

omit hr hu in
theorem all_rights (ho : owners g P F i={J}) (hb : a.basic i)
    (hs : ¬v.selected J ∨ i=finalMask g P F T J) :
    v.entitled w v.rule i=1 := by
  rw [v.basic_share w hb v.rule,ite_eq_left]
  intro L hL hl
  have hx := mem_singleton.mp (ho ▸ hL : L ∈ ({J} : Finset (Finset V)))
  subst L
  have he := hs.resolve_left (not_not.mpr hl)
  exact ⟨he.symm ▸ (v.premium hl).1,(isolate_id ho).trans he⟩

theorem pure_full (ho : owners g P F (word g U)={J}) (hb : a.basic (word g U))
    (ha : word g U ∈ v.menu.enabled) (hs : ¬v.selected J) :
    v.normalCash (word g U) ≤ v.cashAt w r U := by
  have hm : (owners g P F (word g U)).card=1 := by rw [ho,card_singleton]
  have hx := a.wide_edge hr hu
  have he := v.fund_nn hr hu v.rule
  let i := word g U
  rw [v.equivalent,v.all_rights w ho hb (.inl hs),one_mul,normalCash,ite_eq_left ha]
  change min (s₀ i-p+(R85.J-s₀ i)*v.part i) (W+(1-v.part i)*s₀ i) ≤ _
  by_cases hn : g.width F (Net.tag U)=1
  · exact min_le_of_left_le (by linarith only [v.net_one hr hu hm hn,he])
  exact min_le_of_right_le (by linarith only [v.net_two hr hu (by omega) (by omega),he])

theorem pure_last (ho : owners g P F (word g U)={J}) (hb : a.basic (word g U))
    (hs : v.selected J) (hi : word g U=finalMask g P F T J) : k ≤ v.cashAt w r U := by
  have hm : (owners g P F (word g U)).card=1 := by rw [ho,card_singleton]
  have hx := a.wide_edge hr hu
  have he := v.fund_nn hr hu v.rule
  have ht := (v.premium hs).2.2
  rw [←hi] at ht
  rw [v.equivalent,v.all_rights w ho hb (.inr hi),one_mul]
  by_cases hn : g.width F (Net.tag U)=1
  · linarith only [v.net_one hr hu hm hn,he,ht.1]
  by_cases h₂ : g.width F (Net.tag U)=2
  · have hd : word g U (v.rule.name J) ≠ 0 := hi.symm ▸ (v.anchor_true hs).2
    have hf := v.thin_fee (c:=v.rule) hr hu hs ho (.inr ⟨h₂,hd⟩)
    change Rates.ω*p ≤ _ at hf
    linarith only [v.net_two hr hu (by omega) h₂.ge,hf,ht.2]
  have hc : Rates.ω*p ≤ Rates.C := by decide +kernel
  linarith only [v.net_three hr hu (by omega) (by omega),he,hc,ht.2]

theorem pure_thin (ho : owners g P F (word g U)={J}) (hb : a.basic (word g U))
    (ha : word g U ∈ v.menu.enabled) (hs : v.selected J) :
    v.slimCash (word g U)-v.anchorFee J (word g U) ≤ v.cashAt w r U := by
  have hm : (owners g P F (word g U)).card=1 := by rw [ho,card_singleton]
  have hx := a.wide_edge hr hu
  let i := word g U
  have he := v.fund_nn hr hu v.rule
  have hv := mul_le_mul_of_nonneg_right (v.assessed_price w hb)
    (v.prices _ (appears_public a.clock hr hu)).1
  rw [slimCash,ite_eq_left ha,v.equivalent]
  change min (s₀ i-p+(R85.J-s₀ i)*v.part i-Rates.ω*(s₀ i-p))
    (W+(1-v.part i)*s₀ i-Rates.ω*s₀ i)-_ ≤ _
  rw [sub_le_iff_le_add]
  by_cases hn : g.width F (Net.tag U)=1
  · apply min_le_of_left_le
    by_cases hh : word g U (v.anchor J)≠0
    · rw [anchorFee,ite_eq_left hh]
      linarith only [v.net_one hr hu hm hn,he,hv]
    have hf := v.thin_fee (c:=v.rule) hr hu hs ho (.inl ⟨hn,not_not.mp hh⟩)
    change Rates.ω*p ≤ _ at hf
    rw [anchorFee,ite_eq_right hh]
    linarith only [v.net_one hr hu hm hn,hf,hv]
  apply min_le_of_right_le
  linarith only [v.net_two hr hu (by omega) (by omega),he,hv,(v.fee_range J (word g U)).1]

end Board
end Scene
end Season
end Era
end
end R85

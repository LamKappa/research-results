import RP.SF85.UpperFees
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

variable {c : Policy g P F T}

theorem resources (hi : i ∈ g.labels P h) :
    Rates.Q*max 0 (p-v.small i)+(v.result i).l*max 0 (p-v.money i) ≤
      (R85.J-s₀ i)*(v.result i).v ∧
    s₀ i*(v.result i).v-W ≤ Rates.Q*v.pay i+(v.result i).l*v.money i ∧
    s₀ i*(v.result i).v-W ≤ 2*p*Rates.θ+Rates.Q*min p (v.pay i)+
      (v.result i).l*min p (v.money i) := by
  have hh := (v.sound.answer hi).1.2.1
  obtain ⟨_,hd,_,hg,hG⟩ := v.sound.matches hi
  unfold Rates.Window.cash at hh
  rw [hd,hg,hG] at hh
  exact hh

theorem single (h₀ : narrows a c) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : a.early (word g U) J) (hn : g.width F (Net.tag U)=1) :
    p ≤ v.fund c r U + (R85.J-s₀ (word g U))*(v.result (word g U)).v := by
  have hi := appears_public a.clock hr hu
  have ht := (v.resources hi).1
  by_cases hl : a.latePoint r U
  · exact (show p ≤ 2 by norm_num [p]).trans ((v.emergency hr hu hl c).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (v.prices _ hi).2) (v.quote hi).1)))
  have ha := v.main_one h₀ hr hu hl he hn
  have hb := v.q_one hr hu hl he hn
  have eq (x : ℚ) : p-min p x=max 0 (p-x) := by
    rcases le_total p x with h|h
    · rw [min_eq_left h,sub_self,max_eq_left (sub_nonpos.mpr h)]
    rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  rw [←eq,←eq] at ht
  unfold fund reserve
  rw [v.exact_single he hn,contactFee,ite_eq_right hl]
  norm_num [β,Rates.Q,Rates.θ,Rates.ω] at ht ⊢
  linarith only [ha,hb,ht]

theorem pair (h₀ : narrows a c) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : a.early (word g U) J) (hn : g.width F (Net.tag U)=2) :
    s₀ (word g U)*(v.result (word g U)).v-W ≤ v.fund c r U := by
  have hi := appears_public a.clock hr hu
  by_cases hl : a.latePoint r U
  · have he := (mul_le_of_le_one_right (v.prices _ hi).1 (v.quote hi).2.1).trans
      (v.prices _ hi).2
    apply le_trans _ (v.emergency hr hu hl c)
    linarith only [he,W_pos,show R85.J ≤ 1 by norm_num [R85.J]]
  obtain ⟨h₁,h₂⟩ := (v.resources hi).2
  have hq := v.q_two hr hu hl he hn
  unfold fund reserve
  rw [v.exact_double he hn,contactFee,ite_eq_right hl,mul_zero,add_zero]
  unfold double at hq ⊢
  by_cases ht : a.passes J U
  · rw [ite_eq_left ht] at hq ⊢
    linarith only [h₁,mul_le_mul_of_nonneg_left hq Rates.Qpos.le,
      mul_nonneg (show 0≤Rates.θ from Rates.ωpos.le) (v.rootsOnly.nonnegative c hr hu)]
  rw [ite_eq_right ht] at hq ⊢
  have hb := v.main_two h₀ hr hu he hn ht
  linarith only [h₂,mul_le_mul_of_nonneg_left hq Rates.Qpos.le,
    mul_le_mul_of_nonneg_left hb (show 0≤Rates.θ from Rates.ωpos.le)]

theorem unpaid (h₀ : narrows a c) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : awaiting a U) : (1-Rates.Q)*p ≤ v.fund c r U := by
  by_cases hl : a.latePoint r U
  · exact (show (1-Rates.Q)*p ≤ 2 by norm_num [Rates.Q,p]).trans (v.emergency hr hu hl c)
  have ht := deferred (p₀:=v.rootsOnly) h₀ hr hu hl he (.inl rfl)
  unfold fund reserve
  rw [v.exact_deferral he]
  have hq := v.long.nonnegative v.full hr hu
  rw [contactFee,ite_eq_right hl]
  norm_num [β,Rates.Q,Rates.θ,Rates.ω]
  linarith only [ht,hq]

theorem thin_fee (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hs : c.shrink J) (ho : owners g P F (word g U)={J})
    (hc : g.width F (Net.tag U)=1 ∧ word g U (c.name J)=0 ∨
       g.width F (Net.tag U)=2 ∧ word g U (c.name J)≠0) :
    Rates.θ*p ≤ v.fund c r U := by
  have h0 := v.rootsOnly.cover c
  have hd : (v.rootsOnly.ledger c).roots J={c.name J} := ite_eq_left hs
  have hpay : p ≤ v.rootsOnly.proceeds c r U := by
    rcases hc with ⟨hn,h⟩|⟨hn,h⟩
    · exact h0.shrinkSingle hr hu rfl hd h ho hn
    exact h0.shrinkPair hr hu rfl hd h ho hn
  have hi := appears_public a.clock hr hu
  have he := v.quote hi
  have h₃ : 0 ≤ v.reserve U := (v.income_bounds hi he.2.2.1 he.2.2.2.1).1
  have hf : 0 ≤ a.contactFee r U := by unfold contactFee;split <;>norm_num
  unfold fund
  linarith only [mul_le_mul_of_nonneg_left hpay (show 0≤Rates.θ from Rates.ωpos.le),
    h₃,hf,mul_nonneg Rates.Qpos.le (v.long.nonnegative v.full hr hu)]
end Board
end Scene
end Season
end Era
end
end R85

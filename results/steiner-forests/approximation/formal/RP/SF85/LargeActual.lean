import RP.SF85.ThreeFees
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
theorem price_many (i : Mask D) :
    0 ≤ Rates.M (v.charged i) ∧ Rates.M (v.charged i) ≤ Rates.C ∧
      4*Rates.M (v.charged i) ≤ 4*(2*R85.u-p)-2*R85.u-R85.J := by
  obtain ⟨hp,_,hu,_,hm⟩ := v.types i
  have he := Rates.Mmono (v.external_ok i).2
  exact ⟨hp.trans (hu.trans hm),he.trans (by decide +kernel),
    (mul_le_mul_of_nonneg_left he (show (0:ℚ)≤4 by norm_num)).trans (by decide +kernel)⟩

theorem large_cash (hd : 3≤(owners g P F (word g U)).card)
    (hw : 4≤g.width F (Net.tag U)) :
    v.extras r U + (R85.J-s₀ (word g U)) ≤ v.net r U := by
  let i := word g U
  let n := (g.width F (Net.tag U):ℚ)
  have hi := appears_public a.clock hr hu
  have h₁ := mul_le_of_le_one_right (v.prices _ hi).1 (v.quote hi).2.1
  have h₂ : v.extras r U ≤ ((owners g P F i).card:ℚ)*Rates.M (v.charged i) := by
    apply (sum_le_sum (s:=owners g P F i) (fun J _ => (v.extra_range r J i).2)).trans
    rw [sum_const,nsmul_eq_mul]
  obtain ⟨h₀,hC,h₄⟩ := v.price_many i
  have hx := h₂.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.width_floor hr hu)) h₀)
  have h₃ : (4:ℚ)≤n := by unfold n;exact_mod_cast hw
  have hm : Rates.M (v.charged i) ≤ 2*R85.u-p := hC.trans_eq (by decide +kernel)
  have he := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h₃)
  have ha := mul_nonneg J_pos.le (v.not_pair hr hu (by omega))
  change s₀ i*v.part i ≤ s₀ i at h₁
  change v.extras r U+(R85.J-s₀ i) ≤
    (2*R85.u-p)*n-2*R85.u+R85.J*v.rebateAt (Net.tag U)-s₀ i*v.part i
  linarith only [hx,h₁,h₄,he,ha]

theorem room_for_time (hn : a.normal r U) : k ≤ R85.J-s₀ (word g U)+v.piece w r U := by
  have h₁ := (v.prices _ (appears_public a.clock hr hu)).2
  have h₂ := mul_le_mul_of_nonneg_left (v.common w hr hu hn)
    (v.prices _ (appears_public a.clock hr hu)).1
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-(b₀-Rates.ω) by decide +kernel)
  have h₄ : k ≤ (b₀-Rates.ω)*R85.J := by decide +kernel
  rw [piece]
  linarith only [h₂,h₃,h₄,v.fund_nn hr hu v.rule]

theorem large_paid (hd : 3 ≤ (owners g P F (word g U)).card)
    (hw : 4 ≤ g.width F (Net.tag U)) : v.whole r U ≤ v.cashAt w r U := by
  have hh := v.large_cash hr hu hd hw
  have hm : 2 ≤ (owners g P F (word g U)).card := by omega
  rw [v.charge_core hr hu hm,v.pieces]
  change v.extras r U + _ ≤ _
  split
  next hn =>
    linarith only [hh,a.ceiling hr hu hm,v.room_for_time w hr hu hn]
  have hx := (v.prices _ (appears_public a.clock hr hu)).2
  linarith only [hh,hx,v.piece_nn w hr hu]

end Board
end Scene
end Season
end Era
end
end R85

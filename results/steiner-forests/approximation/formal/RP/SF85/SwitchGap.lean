import RP.SF85.ExtraBudget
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


def faithful (i : Mask D) := respects (h:=h) v.rule i

theorem lost_right (h₀ : ¬ v.faithful (word g U)) :
    ∃ J ∈ owners g P F (word g U),v.selected J ∧ (count g P F r J=2 → g.x P h (word g U)≤1) := by
  unfold faithful respects at h₀
  push Not at h₀
  obtain ⟨J,hJ,hs,hn⟩ := h₀
  exact ⟨J,hJ,hs,fun ht => le_of_not_gt fun hx => hn hx (two_rows a.clock hr hu hJ ht)⟩

theorem refund_subtract (hj : J ∈ owners g P F (word g U)) {d₂ : ℚ} (hd : 0≤d₂)
    (hh : requested g P F T r (word g U) → Rates.M (v.charged (word g U))≤d₂) :
    let i := word g U
    v.extras r U + v.provision r U J d₂ ≤
      (amount2 g P F r i:ℚ)*d₂+amount3 g P F T r i*Rates.P (v.charged i)+v.frontDue r U +
      v.extraPrice r J i := by
  intro i
  let S := owners g P F (word g U)
  let c j := v.extraPrice r j (word g U)
  let u j := v.provision r U j d₂
  have ht : ∑ j ∈ S.erase J,c j ≤ ∑ j ∈ S.erase J,u j :=
    sum_le_sum fun _ hJ => v.each_provision hr hu (mem_erase.mp hJ).2 hd hh
  refine le_trans ?_ (add_le_add (v.total_provision hr hu d₂) le_rfl)
  change (∑ j ∈ S,c j) + u J ≤ (∑ j ∈ S,u j)+c J
  rw [←add_sum_erase _ _ hj,←add_sum_erase S u hj]
  linarith only [ht]

theorem discount_three (hj : J ∈ owners g P F (word g U)) (hs : v.selected J)
    (hn : count g P F r J≠2) (ha : a.normal r U)
    {d₂ : ℚ} (hd : 0≤d₂)
    (hh : requested g P F T r (word g U) → Rates.M (v.charged (word g U))≤d₂) :
    let i := word g U
    amount2 g P F r i+amount3 g P F T r i < (owners g P F i).card ∧
    v.extras r U ≤ (amount2 g P F r i:ℚ)*d₂ +
       (amount3 g P F T r i:ℚ)*Rates.P (v.charged i)+Rates.R (v.charged i) := by
  have hx := a.auxiliary hr hs.2.1 hn hj hu
  have hy := (mem_filter.mp hx).2.2
  have ht := (v.refund_subtract hr hu hj hd hh)
  dsimp only at ht
  have hp := (a.regular_group hr (mem_filter.mpr ⟨hu,hj⟩)).mp ha
  have ha' : amount2 g P F r (word g U)+amount3 g P F T r (word g U) <
      (owners g P F (word g U)).card :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (card_pos.mpr ⟨J,hx⟩)) (allowed_chairs ..)
  have he : ¬late3 g P F T r J := fun h => h.2.2 hy
  simp only [provision,ite_eq_right hn,ite_eq_right he,ite_eq_left (And.intro hn hy),
    ite_eq_left ha,extraPrice,ite_eq_left hs.1,ite_eq_left hy,ite_eq_left hp,
    ite_eq_left hs,frontDue,ite_eq_left (And.intro ha ha'),zero_add] at ht
  refine ⟨ha',?_⟩
  linarith only [ht]

theorem discount_two (hj : J ∈ owners g P F (word g U)) (hs : v.selected J)
    (hn : count g P F r J=2) :
    let i := word g U
    v.extras r U + Rates.M (v.charged i) ≤
       (amount2 g P F r i:ℚ)*Rates.M (v.charged i) +
       (amount3 g P F T r i:ℚ)*Rates.P (v.charged i)+v.frontDue r U+
       Rates.R (v.charged i) := by
  have hy := v.types (word g U)
  have hx := v.refund_subtract hr hu hj (hy.1.trans (hy.2.2.1.trans hy.2.2.2.2)) (fun _ => le_rfl)
  have he : ¬late3 g P F T r J := fun h => by have := h.1;omega
  have hz : ¬(count g P F r J≠2 ∧ prior g P F T r J) := fun h => h.1 hn
  simpa only [provision,ite_eq_right hz,ite_eq_left hn,ite_eq_right he,add_zero,extraPrice,
    ite_eq_left hs.1,ite_eq_left hs] using hx

end Board
end Scene
end Season
end Era
end
end R85

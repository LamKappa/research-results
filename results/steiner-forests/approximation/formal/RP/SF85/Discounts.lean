import RP.SF85.SwitchGap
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


theorem partial_credit (hn : a.normal r U) (hs : ¬v.faithful (word g U)) :
    let i := word g U
    let m := amount2 g P F r i
    let n := amount3 g P F T r i
    (m+n<(owners g P F i).card ∧
      v.extras r U ≤ (m:ℚ)*Rates.M (v.charged i)+n*Rates.P (v.charged i)+Rates.R (v.charged i)) ∨
    (m+n=(owners g P F i).card ∧ 0<m ∧ g.x P h i≤1 ∧
      v.extras r U ≤ ((m-1:ℕ):ℚ)*Rates.M (v.charged i)+n*Rates.P (v.charged i)+Rates.R (v.charged i)) := by
  intro i m n
  obtain ⟨J,hj,hJ,h₁⟩ := v.lost_right hr hu hs
  have hy := v.types i
  by_cases hc : count g P F r J=2
  · have hz : 0<m := both_count hj hc
    have h₂ : v.extras r U+Rates.M (v.charged i) ≤
        (m:ℚ)*Rates.M (v.charged i)+n*Rates.P (v.charged i)+
        v.frontDue r U+Rates.R (v.charged i) := v.discount_two hr hu hj hJ hc
    rcases lt_or_eq_of_le (show m+n≤(owners g P F i).card from combined ..) with ht|ht
    · left
      refine ⟨ht,?_⟩
      have he : v.frontDue r U=Rates.U (v.charged i) := ite_eq_left (And.intro hn ht)
      rw [he] at h₂
      linarith only [h₂,hy.2.2.2.2]
    right
    refine ⟨ht,hz,h₁ hc,?_⟩
    have he : v.frontDue r U=0 := ite_eq_right (fun h => ht.not_lt h.2)
    rw [he] at h₂
    rw [Nat.cast_sub hz,Nat.cast_one]
    linarith only [h₂]
  exact .inl (v.discount_three hr hu hj hJ hc hn
    (hy.1.trans (hy.2.2.1.trans hy.2.2.2.2)) fun _ => le_rfl)

theorem minimal_cost (hn : a.normal r U) (hs : ¬v.faithful (word g U))
    (hrq : ¬requested g P F T r (word g U)) :
    let i := word g U
    amount2 g P F r i < (owners g P F i).card ∧ v.extras r U ≤ Rates.R (v.charged i) := by
  obtain ⟨J,hj,hJ,_⟩ := v.lost_right hr hu hs
  have hc : count g P F r J≠2 := fun h => hrq ⟨J,hj,.inl ⟨h,hJ.1⟩⟩
  have hf := v.discount_three hr hu hj hJ hc hn (le_rfl : (0:ℚ)≤0) (fun h => (hrq h).elim)
  simpa only [no_requirement hrq,Nat.add_zero,Nat.cast_zero,mul_zero,zero_mul,zero_add] using hf

theorem pair_assess (hd : (owners g P F (word g U)).card=2) :
    let i := word g U
    v.whole r U ≤ v.extras r U+if a.normal r U then Rates.due (amount2 g P F r i) else 0 := by
  rw [v.charge_core hr hu hd.ge]
  exact add_le_add le_rfl (by split; exact a.two_seats hr hu hd;exact le_rfl)

include a in
omit [DecidableEq D] [Fintype E] in
theorem no_ordinary (hk : ¬a.known (word g U)) : ¬a.normal r U :=
  fun hh => hk (a.ordinary_group hr hu hh).1

theorem below_pair (hd : (owners g P F (word g U)).card=2)
    (hk : ¬a.known (word g U)) :
    v.whole r U ≤ Rates.M (v.charged (word g U)) := by
  have hh := no_ordinary (a:=a) hr hu hk
  have hx := v.pair_assess hr hu hd
  have hv := v.regular_extra hr hu
  simp only [frontDue,hh,false_and,ite_false,add_zero] at hx hv
  have ht := a.at_one hr hu hk
  have hm : (amount2 g P F r (word g U):ℚ) + amount3 g P F T r (word g U) ≤ 1 := by
    exact_mod_cast (show amount2 g P F r (word g U)+amount3 g P F T r (word g U) ≤ 1 by omega)
  have ha := v.types (word g U)
  have hn := ha.2.2.1.trans ha.2.2.2.2
  have he := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℚ) (amount3 g P F T r (word g U)))
  linarith only [hx,hv,he,mul_le_mul_of_nonneg_right hm (ha.1.trans hn)]

end Board
end Scene
end Season
end Era
end
end R85

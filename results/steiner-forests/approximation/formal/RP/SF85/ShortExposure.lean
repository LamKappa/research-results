import RP.SF85.ByDay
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


def capacity (v : Board a cfg s₀ τ) :=
  100 ≤ pad ∧ ∀ r ∈ T,∀ J,∀ i, (∑ U ∈ traffic g P F r J,v.source i (word g U)) ≤ pad/100

theorem paid_by_list {K : ℕ} (hs : ∀ i ∈ v.menu.enabled,(v.menu.packet i).items.card ≤ K)
    (r : Era V E) (J : Finset V) (i : Mask D) :
    (∑ U ∈ traffic g P F r J,v.source i (word g U)) ≤ 2*(K:ℚ) := by
  by_cases h : i ∈ v.menu.enabled
  · let X := (traffic g P F r J).filter fun U => word g U ∈ v.dial.touched i
    have hx : X.card ≤ 2*K := by
      apply le_trans (width_named g r (v.menu.packet i).items ?_) (Nat.mul_le_mul_left 2 (hs i h))
      intro U hu
      obtain ⟨h₀,h₁⟩ := mem_filter.mp hu
      exact ⟨(mem_filter.mp h₀).1,(Rates.NamedPool.touches.mp h₁).2.2⟩
    simp only [source,h,true_and,←sum_filter]
    change (∑ U ∈ X,v.charged (word g U)) ≤ _
    have hb := sum_le_sum (s:=X) fun U _ => (v.external_ok (word g U)).2.trans
      (by decide +kernel : p ≤ 1)
    rw [sum_const,nsmul_eq_mul,mul_one] at hb
    exact hb.trans (by exact_mod_cast hx)
  simp [source,h]

theorem ready {K : ℕ} (hK : 1≤K)
    (hs : ∀ i ∈ v.menu.enabled,(v.menu.packet i).items.card ≤ K)
    (hc : 1000000*(K:ℚ)*periods^3 ≤ baseRank) : v.capacity := by
  have he := (tier_space hK hc).2.2.2
  rw [tiny,one_div,←div_eq_mul_inv,div_le_iff₀ positive_base] at he
  change 1000*((K:ℚ)+1) ≤ pad at he
  have hk : (0:ℚ)≤K := Nat.cast_nonneg _
  exact ⟨by linarith only [he,hk],fun r _ J i => (v.paid_by_list hs r J i).trans
    (by linarith only [he,hk])⟩

theorem outgo_all (h₀ : v.capacity) {Z : Finset (Mask D)} (hl : Z.card ≤ 5)
    (hr : r ∈ T) (J : Finset V) :
    (∑ U ∈ traffic g P F r J, v.outgo Z (word g U)) ≤ pad/20 := by
  unfold outgo
  rw [sum_comm]
  have hc := sum_le_sum (s:=Z) (fun i _ => h₀.2 r hr J i)
  rw [sum_const,nsmul_eq_mul] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_right (show (Z.card:ℚ)≤5 by exact_mod_cast hl)
    (div_nonneg pad_nn (by norm_num))).trans (by linarith))

theorem too_early (h₀ : v.capacity) {f : Journal V E D}
    (hn : ¬a.regular r J) (he : assisted g P F T r J)
    (hm : -(pad/2) ≤ ∑ U ∈ traffic g P F r J, (v.gift r U J+f r (word g U))) :
    2 ≤ v.byDay J f r := by
  rw [v.by_day,can_cover hn he]
  linarith only [h₀.1,hm]

theorem incoming_part (Z : Finset (Mask D)) (hi : i ∈ g.labels P h) :
    -v.outgo Z i ≤ v.netAt Z i := by
  unfold netAt
  have he := (v.debit_ok hi).1
  split <;> linarith only [he]

theorem early_cost {Z : Finset (Mask D)}
    (h₀ : v.capacity) (hl : Z.card ≤ 5) (hr : r ∈ T) (J : Finset V) :
    -(pad/20) ≤ ∑ U ∈ traffic g P F r J, v.netAt Z (word g U) := by
  have he := neg_le_neg (v.outgo_all h₀ hl hr J)
  rw [←sum_neg_distrib] at he
  exact he.trans (sum_le_sum fun U hu => v.incoming_part Z
    (appears_public a.clock hr (mem_filter.mp hu).1))

end Board
end Scene
end Season
end Era
end
end R85

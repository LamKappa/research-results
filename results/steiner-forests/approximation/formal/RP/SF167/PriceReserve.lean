import RP.SF167.CriticalIncome
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)

theorem extra_zero {i : Mask D} (hi : i ∈ g.labels P h) :
    0 ≤ (B.base i).bonus (B.state i) := by
  have hv := (B.price_ok hi).valid
  have h₀ := hv.1
  have h₁ := hv.2.2.1
  have hs : 0 ≤ Price.slope := by norm_num [Price.slope,Price.grid]
  cases B.state i <;> simp only [Price.Base.bonus] <;> positivity

theorem price_floor (hi : i ∈ g.labels P h) : -4 ≤ B.firstPrice i ∧ -4 ≤ B.otherPrice i := by
  obtain ⟨hs,he⟩ := B.amount hi
  have hv := B.nonneg i hi
  have ht := (B.range hi).2.2
  have h₀ := mul_le_mul_of_nonneg_right (he.trans Price.rate_le) hv
  have h₁ := mul_nonneg r_pos.le hv
  have h₂ := B.extra_zero hi
  have hw : 0 ≤ Price.w := by norm_num [Price.w,Price.grid]
  unfold firstPrice otherPrice Price.H Price.B
  norm_num [massCap] at ht
  constructor <;> linarith only [hs,hv,ht,h₀,h₁,h₂,hw]

theorem pay_nn (hi : i ∈ g.labels P h) (J : Finset V) : 0 ≤ B.basicPay J i := by
  have he := B.timing J
  have hx := he.x
  have hy : 0 ≤ B.biasTime J := sub_nonneg.mpr he.sub
  have hz := he.z
  have hn := non_nn g F T i
  have h₀ := B.reward_nn hi
  have h₁ := g.public_nn P h i
  have hu : 0 ≤ averageSaving g P F h T i :=
    add_nonneg (div_nonneg h₁ (by norm_num)) (div_nonneg (le_max_left ..) (by norm_num))
  dsimp only [basicPay]
  split_ifs <;> positivity

theorem emergency (J : Finset V) (hi : i ∈ g.labels P h) :
    B.due J i-B.levy J i ≤ B.basicIncome J i+10*g.publicTime P h i := by
  have hm := g.public_nn P h i
  have he : -2 ≤ B.denomination J := by
    unfold denomination
    have h₀ := (B.adjustment J).1
    have hv := (B.timing J).lo
    have hl : Price.a ≤ 1 := by norm_num [Price.a,activityRate]
    by_cases hJ : chosenLast g P F h T J
    · have h₁ := Pricing.exposure_fraction a.history
        (last_posted a.clock (qualified a.clock hJ).1)
      have ht := mul_le_mul_of_nonneg_left hv h₁.1
      linarith only [ht,h₀,hl,mul_le_mul_of_nonneg_left h₁.2.1 Price.g0.le]
    change -2 ≤ B.denomination J
    rw [(B.adjust_off hJ).2]
    norm_num
  have hx : -2*g.publicTime P h i ≤ B.levy J i := by
    unfold levy
    split
    · exact mul_le_mul_of_nonneg_right he hm
    linarith only [hm]
  have h₁ := mul_le_mul_of_nonneg_right (B.price_floor hi).1 (single_nn g F T i)
  have h₂ := mul_le_mul_of_nonneg_right (B.price_floor hi).2 (non_nn g F T i)
  have h₃ := two_parts a i
  have hl := (B.timing J).total.trans Price.lowω.le
  have h₄ := mul_le_mul_of_nonneg_right hl (B.reward_nn hi)
  have h₅ := mul_le_mul_of_nonneg_right ((B.amount hi).2.trans Price.rate_le) hm
  unfold basicIncome exposure
  unfold reward at *
  linarith only [hx,h₁,h₂,h₃,h₄,h₅,B.due_upper J i,B.pay_nn hi J]

def reservePrice (_a : Scene g P F h Y T) (L : ListOf D) (J : Finset V) (i : Mask D) :=
  (if i ∉ L.enabled then 10*g.publicTime P h i else 0) +
  (if chosenLast g P F h T J ∧ briefTime g P F h T J i then 10*g.publicTime P h i else 0)

theorem charged (hi : i ∈ a.pureWords J) :
    B.due J i-B.levy J i ≤ B.basicIncome J i+reservePrice a B.menu J i := by
  have hx := (mem_filter.mp hi).1
  have hq := g.public_nn P h i
  rw [reservePrice]
  by_cases h₀ : i ∈ B.menu.enabled
  · rw [ite_eq_right (not_not.mpr h₀),zero_add]
    split
    · exact B.emergency J hx
    next he =>
      rw [add_zero]
      by_cases hJ : chosenLast g P F h T J
      · by_cases hh : i=finalMask g P F T J
        · subst i;exact B.last_lower hJ h₀
        rw [levy,ite_eq_right (Ne.symm hh),sub_zero]
        have hi' : i ∈ otherBasic a J := mem_erase.mpr ⟨hh,hi⟩
        by_cases hp : Pricing.priority g P h (finalMask g P F T J)=true
        · exact (B.priority_cash hJ hp hi' h₀ (fun h => he ⟨hJ,h⟩)).trans
            (B.critical_rate hJ hp hi' h₀)
        exact B.plain_other hJ (Bool.eq_false_iff.mpr hp) hi' h₀
      have ha : B.levy J i=0 := by simp [levy,(B.adjust_off hJ).2]
      rw [ha,sub_zero]
      exact B.generic_case hJ h₀
  rw [ite_eq_left h₀]
  apply (B.emergency J hx).trans
  apply add_le_add le_rfl
  exact le_add_of_nonneg_right (by split <;> linarith only [hq])

end Brief
end
end R67.Era.Season.Scene

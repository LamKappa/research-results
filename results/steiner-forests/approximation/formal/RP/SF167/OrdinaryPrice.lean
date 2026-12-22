import RP.SF167.LastCharge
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


theorem no_shift (hj : ¬chosenLast g P F h T J) (i : Mask D) :
    B.due J i = 2*Price.a/3*g.publicTime P h i := by
  rw [←total.amount a.clock]
  exact total.eq fun _ _ => ite_eq_right hj

theorem generic_case (hj : ¬chosenLast g P F h T J) (hi : i ∈ B.menu.enabled) :
    B.due J i ≤ B.basicIncome J i := by
  rw [B.no_shift hj]
  have hv := ((B.price_ok (B.law.listed hi)).pure_ok ((B.present _).mpr hi)).three
  apply B.no_anchor
  · rw [B.no_last hj];rfl
  · rw [B.no_last hj,mul_comm _ (Price.idle.x)]
    exact hv.1
  · rw [B.no_last hj,mul_comm _ (Price.idle.x)]
    exact hv.2

theorem non_anchor (hJ : chosenLast g P F h T J)
    (hn : Pricing.priority g P h (finalMask g P F T J)=false) :
    (B.phase J).U=0 ∧ (B.phase J).z=0 ∧ B.adjust J ≤ (B.phase J).c := by
  obtain ⟨h₁,h₂,h₃⟩ := B.ordinary_last hJ hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv⟩ := h₁.shape
  exact ⟨(hv (by decide)).2,(hv (by decide)).1,mul_le_of_le_one_right h₂ (theta_range a hJ).2⟩

theorem paid_ordinary (hJ : chosenLast g P F h T J)
    (hn : Pricing.priority g P h (finalMask g P F T J)=false)
    (hi : i ∈ otherBasic a J) :
    B.due J i ≤ (Price.a+Pricing.fraction g P h i*(B.phase J).c)/2*g.publicTime P h i := by
  obtain ⟨hne,hp⟩ := mem_erase.mp hi
  let f := Pricing.fraction g P h i
  let y := g.publicTime P h i
  have hq := (Pricing.exposure_fraction a.history (mem_filter.mp hp).1).2.1
  obtain ⟨hu,_,hadj⟩ := B.non_anchor hJ hn
  have he (b) (hb : b ∈ timesOf g T i) : B.seat J b =
      B.reduced J+Price.a/4 * normalWeight g P F T J b := by
    have h₀ := B.premium_range J b
    have hx : B.premium J b=0 := by linarith only [h₀.1,h₀.2,hu]
    rw [seat,ite_eq_left hJ,ite_eq_right (show letter g b ≠ finalMask g P F T J from
        fun h => hne ((mem_times.mp hb).2.symm.trans h)),normalWeight,hx]
    unfold reduced perSeat
    split <;> ring
  unfold due
  rw [total.eq he,total.add,total.amount a.clock,total.scale]
  have hnn := g.public_nn P h i
  by_cases ht : Pricing.priority g P h i=true → avoids i (finalMask g P F T J)
  · have hx := ordinary_cap a (mem_filter.mp hp).1 ht
    have h₁ := mul_le_mul_of_nonneg_left hx (show 0≤Price.a/4 by linarith only [Price.g0])
    have h₂ : (B.reduced J+Price.a/4*f) ≤ (Price.a+f*(B.phase J).c)/2 := by
      have hf : 0≤1-f := sub_nonneg.mpr hq
      have hc := (B.timing J).hi
      have hv := mul_nonneg hf (show 0≤Price.a-2*(B.phase J).c by linarith only [hc,Price.gK])
      unfold reduced
      linarith only [hv,hadj]
    linarith! only [h₁,mul_le_mul_of_nonneg_right h₂ hnn]
  push Not at ht
  obtain ⟨_,hd⟩ := ht
  unfold avoids at hd
  push Not at hd
  obtain ⟨d,hd,hd'⟩ := hd
  have hx := touched_clock (a:=a) hJ hn hi hd hd'
  have h₁ := mul_le_mul_of_nonneg_left hx (B.ordinary_last hJ hn).2.1
  have hv : total (timesOf g T i) (normalWeight g P F T J) ≤ 1*y := by
    unfold y
    rw [←total.amount a.clock]
    exact total.le fun _ _ => (normal_nn ..).2
  unfold reduced adjust
  unfold y at hv
  linarith only [mul_le_mul_of_nonneg_right h₁ hnn,
    mul_le_mul_of_nonneg_left hv Price.g0.le]

theorem plain_other (hJ : chosenLast g P F h T J)
    (hn : Pricing.priority g P h (finalMask g P F T J)=false)
    (hi : i ∈ otherBasic a J) (hv : i ∈ B.menu.enabled) :
    B.due J i ≤ B.basicIncome J i := by
  obtain ⟨hp,_,hy⟩ := B.ordinary_last hJ hn
  have hx := ((B.price_ok (B.law.listed hv)).pure_ok ((B.present _).mpr hv)).regular _ hp
  exact (B.paid_ordinary hJ hn hi).trans (B.no_anchor hy hx.1 hx.2)
end Brief
end
end R67.Era.Season.Scene

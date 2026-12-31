import RP.SF167.PriorityTime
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

theorem amber (hJ : chosenLast g P F h T J) (hi : i ∈ otherBasic a J)
    (hb : b ∈ timesOf g T i) :
    B.seat J b ≤ B.reduced J+Price.a/4*normalWeight g P F T J b+B.surcharge J i := by
  have he := (mem_times.mp hb).2
  have hx : B.premium J b ≤ B.surcharge J i := by
    unfold premium surcharge
    rw [he]
    split
    · exact le_rfl
    split
    · exact le_rfl
    exact neg_le_self (B.timing J).U
  rw [seat,ite_eq_left hJ,ite_eq_right (show letter g b ≠ finalMask g P F T J from
        fun h => (mem_erase.mp hi).1 (he.symm.trans h)),normalWeight]
  split
  · rw [mul_zero,add_zero]
    exact le_add_of_nonneg_right (B.surcharge_limit J i).1
  unfold reduced perSeat
  linarith only [hx]

theorem priority_cash (hJ : chosenLast g P F h T J)
    (hp : Pricing.priority g P h (finalMask g P F T J)=true)
    (hi : i ∈ otherBasic a J) (hk : i ∈ B.menu.enabled)
    (hn : ¬briefTime g P F h T J i) :
    let f := Pricing.fraction g P h i
    let q := multiple g P F h T i
    B.due J i ≤ (Price.a*(1+f)/4+(B.phase J).c/2+
      B.surcharge J i*Price.affected (B.kind i) f q)*g.publicTime P h i := by
  intro f q
  have h₀ := (mem_filter.mp (mem_erase.mp hi).2).1
  have hh := priority_disjoint (a:=a) hJ hp hi
  have h₁ := ordinary_cap a h₀ hh
  have h₂ := high_time a h₀ hh
  have h₃ := B.surcharge_limit J i
  have ha := B.adjust_on hp
  by_cases hc : B.kind i=.capOrd
  · have hv := total.le (A:=timesOf g T i) fun _ hb => B.amber hJ hi hb
    rw [total.add,total.add,total.amount a.clock,total.amount a.clock,total.scale] at hv
    rw [Price.affected,ite_eq_left (beq_iff_eq.mpr hc)]
    have hx := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ Price.a/4 by linarith only [Price.g0])
    unfold due f
    rw [reduced,ha] at hv
    linarith only [hx,hv]
  have hv := total.le (A:=timesOf g T i) fun _ hb => B.unit_claim hJ hi hk hn hb hc
  rw [total.add,total.add,total.amount a.clock,total.scale,total.scale] at hv
  rw [Price.affected,ite_eq_right (mt beq_iff_eq.mp hc)]
  have hx := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₃.2)
  have hy := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num : (0:ℚ)≤2) h₃.1)
  rw [reduced,ha] at hv
  unfold due f q
  linarith only [hv,hx,hy]

theorem critical_rate (hJ : chosenLast g P F h T J)
    (hp : Pricing.priority g P h (finalMask g P F T J)=true)
    (hi : i ∈ otherBasic a J) (hk : i ∈ B.menu.enabled) :
    let f := Pricing.fraction g P h i
    let q := multiple g P F h T i
    (Price.a*(1+f)/4+(B.phase J).c/2+
      B.surcharge J i*Price.affected (B.kind i) f q)*g.publicTime P h i ≤ B.basicIncome J i := by
  intro f q
  let e := decide (i ∉ a.designated B.v J)
  let H := finalMask g P F T J
  have h₀ := (mem_filter.mp (mem_erase.mp hi).2).1
  have h₁ : B.rule H ≠ .ordinary := fun h => Bool.false_ne_true ((B.ordinary.mp h).symm.trans hp)
  have h₂ : Price.Permits (B.rule H) (B.phase J) := by
    rw [phase,ite_eq_left hJ]
    exact B.permitted _
  obtain ⟨h₃,h₄,h₅,h₆,h₇⟩ := fractions a h₀
  have hx := ((B.price_ok h₀).pure_ok ((B.present i).mpr hk)).critical
    (B.rule H) h₁ (B.phase J) h₂ q h₃ h₄ e
  have hl : Price.due (B.s i) f q (B.kind i) e (B.phase J)*g.publicTime P h i ≤
      B.firstPrice i*singleTime g F T i+B.otherPrice i*nonSingle g F T i := by
    apply (mul_le_mul_of_nonneg_right hx (g.public_nn P h i)).trans_eq
    rw [Price.shareAt,add_mul,mul_comm (1-q),mul_comm q,mul_assoc,mul_assoc _ q,h₅,h₆]
    rfl
  unfold Price.due at hl
  simp only [basicIncome,exposure,basicPay,(mem_erase.mp hi).1,ite_false,biasTime,reward,
    surcharge]
  change (1/2+Price.hinge f q)*g.publicTime P h i=averageSaving g P F h T i at h₇
  change q*g.publicTime P h i=nonSingle g F T i at h₅
  rw [←h₇]
  have hq := congrArg (fun t => (B.phase J).x*t) h₅
  unfold e at hl
  by_cases hde : i ∈ a.designated B.v J
  · simp only [hde,not_true_eq_false,decide_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢
    linarith only [hq,hl]
  simp only [hde,not_false_eq_true,decide_true,ite_false,ite_true] at hl ⊢
  linarith only [hq,hl]

end Brief
end
end R67.Era.Season.Scene

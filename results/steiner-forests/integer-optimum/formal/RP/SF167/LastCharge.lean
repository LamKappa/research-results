import RP.SF167.OrdinaryTime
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


def due (J : Finset V) (i : Mask D) :=
  total (timesOf g T i) (B.seat J)
def levy (J : Finset V) (i : Mask D) :=
  if finalMask g P F T J=i then B.denomination J*g.publicTime P h i else 0
omit [Fintype E] [DecidableEq D] tune in
theorem single_nn (g : Net V E D) (F : Finset E) (T : Finset (Era V E)) (i : Mask D) :
    0≤singleTime g F T i := total.nn fun _ _ => by split <;> norm_num
omit [Fintype E] [DecidableEq D] tune in
theorem non_nn (g : Net V E D) (F : Finset E) (T : Finset (Era V E)) (i : Mask D) :
    0≤nonSingle g F T i := total.nn fun _ _ => by split <;> norm_num
omit [Fintype E] [DecidableEq D] in
theorem no_one_time (a : Scene g P F h Y T) (hn : realUse a i=false) :
    singleTime g F T i = 0 := by
  have hh : ¬a.edgeLabel i := fun h₀ =>
    Bool.eq_false_iff.mp hn (decide_eq_true (Or.inr h₀))
  apply sum_eq_zero
  intro b hb
  have hx : weight g F b≠1 :=
    fun h₂ => hh ((mem_times.mp hb).2 ▸ true_single a (mem_times.mp hb).1 h₂)
  simp only [ite_eq_right hx,zero_mul]

theorem due_upper (J : Finset V) (i : Mask D) :
    B.due J i ≤ 2*g.publicTime P h i := by
  rw [← total.amount a.clock]
  exact total.le fun _ _ => (B.seat_range ..).2
theorem fixed_last (hc : chosenLast g P F h T J) :
    let H := finalMask g P F T J
    B.due J H - B.levy J H =
      (Price.a-Pricing.fraction g P h H*(B.phase J).c)*g.publicTime P h H := by
  intro H
  have hs : B.due J H = (Price.a+B.adjust J)*g.publicTime P h H := by
    rw [←total.amount a.clock]
    apply total.eq
    intro b hb
    rw [seat,ite_eq_left hc,ite_eq_left (mem_times.mp hb).2]
  rw [hs,levy,ite_eq_left rfl,denomination]
  unfold H; ring

theorem first_condition (hJ : chosenLast g P F h T J)
    (hi : finalMask g P F T J∈B.menu.enabled) :
    let i := finalMask g P F T J
    let L := B.phase J
    let t := Price.a-Pricing.fraction g P h i*L.c
    (t+(B.s i-1)*L.x)*singleTime g F T i ≤ B.firstPrice i*singleTime g F T i ∧
    t+(B.s i-2)*L.x-L.y ≤ B.otherPrice i := by
  have hx := B.last_price hi
  dsimp only
  rw [phase,ite_eq_left hJ]
  refine ⟨?_,hx.2.2⟩
  by_cases ht : realUse a (finalMask g P F T J)=true
  · exact mul_le_mul_of_nonneg_right (hx.2.1 ht) (single_nn ..)
  rw [no_one_time a (Bool.eq_false_iff.mpr ht),mul_zero,mul_zero]

theorem last_lower (hJ : chosenLast g P F h T J)
    (hi : finalMask g P F T J∈B.menu.enabled) :
    let i := finalMask g P F T J
    B.due J i-B.levy J i ≤ B.basicIncome J i := by
  intro i
  have hx := B.first_condition hJ hi
  have h₂ := mul_le_mul_of_nonneg_right hx.2 (non_nn g F T i)
  have he := two_parts a i
  have hv := B.fixed_last hJ
  dsimp only at hv
  change B.due J i - B.levy J i = _ at hv
  rw [hv]
  dsimp only [basicIncome,basicPay,exposure,biasTime,reward]
  simp only [ite_eq_left (show i=finalMask g P F T J from rfl)]
  linarith! only [hx.1,h₂,congrArg (fun t => (Price.a-Pricing.fraction g P h i*(B.phase J).c)*t) he,
    congrArg (fun t => (B.s i-1)*(B.phase J).x*t) he]

theorem no_anchor {l : ℚ} (hy : (B.phase J).y=0)
    (h₁ : l+(B.s i-1)*(B.phase J).x ≤ B.firstPrice i)
    (h₂ : l+(B.s i-2)*(B.phase J).x ≤ B.otherPrice i) :
    l*g.publicTime P h i ≤ B.basicIncome J i := by
  have ht := B.timing J
  have hz : (B.phase J).z=0 := le_antisymm (ht.sub.trans_eq hy) ht.z
  have hx := mul_le_mul_of_nonneg_right h₁ (single_nn g F T i)
  have hv := mul_le_mul_of_nonneg_right h₂ (non_nn g F T i)
  have he := two_parts a i
  simp only [basicIncome,exposure,basicPay,biasTime,reward,hy,hz,sub_zero,add_zero,zero_mul]
  linarith only [hx,hv,congrArg (fun t => l*t) he,congrArg (fun t => (B.s i-1)*(B.phase J).x*t) he]

end Brief
end
end R67.Era.Season.Scene

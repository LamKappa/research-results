import RP.SF167.WidePrices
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
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable (D₀ : Comparison a cfg) (key : Mask D → D)


omit [Fintype E] [DecidableEq D] in
theorem partition (a : Scene g P F h Y T) (f : Mask D → ℚ) :
    (∑ J,∑ i ∈ exclusive g P F h J,f i) +
      (∑ i ∈ g.labels P h,if mixed g P F i then f i else 0) =
      ∑ i ∈ g.labels P h,f i := by
  simp only [exclusive,sum_filter]
  rw [sum_comm,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases hm : mixed g P F i
  · have hh (J : Finset V) : owners g P F i ≠ {J} := fun ho => no_mix ho hm
    simp [hh,hm]
  have h₁ : ∃ d, i d ≠ 0 := by
    by_contra! hn
    exact Net.label_ne a.history hi (funext hn)
  obtain ⟨d,hd⟩ := h₁
  have he := position_exclusive (owner_iff.mpr ⟨d,hd,rfl⟩) hm
  rw [ite_eq_right hm,add_zero,he]
  simp

omit [Fintype E] [DecidableEq D] in
theorem total_supplement (D₀ : Comparison a cfg) :
    (∑ i ∈ g.labels P h,supplement D₀ i*g.publicTime P h i) ≤ 12*ε*g.bill F := by
  have he := D₀.matchRows.loss
  have hs : (g.labels P h).filter (fun i => i ∈ D₀.lostRows)=D₀.lostRows := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr D₀.matchRows.admissible]
  simp only [supplement,ite_mul,zero_mul,←sum_filter,hs,←mul_sum]
  linarith only [he]

theorem mixed_cost (hk : Latest g P h key) :
    total (book g T) B.claim ≤
      (∑ i ∈ g.labels P h,if mixed g P F i then B.inflow R D₀ key i else 0)+12*ε*g.bill F := by
  rw [total.split a.clock]
  apply le_trans _ (add_le_add le_rfl (total_supplement D₀))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases hm : mixed g P F i
  · rw [ite_eq_left hm]
    apply le_trans _ (B.mixed_total R D₀ key hk hi hm)
    apply total.le
    intro b hb
    obtain ⟨hb',he⟩ := mem_times.mp hb
    subst i
    exact B.service_all D₀ hb' hm
  have hz : total (timesOf g T i) B.claim=0 := by
    apply sum_eq_zero
    intro b hb
    rw [claim,(mem_times.mp hb).2,ite_eq_right hm,zero_mul]
  rw [hz,ite_eq_right hm,zero_add]
  exact mul_nonneg (by unfold supplement;split <;> norm_num) (g.public_nn ..)

theorem all_rows (hk : Latest g P h key) :
    Price.a*Y ≤ (∑ i ∈ g.labels P h,B.inflow R D₀ key i)+
      62*ε*g.bill F+10*a.lost B.menu := by
  rw [←partition a]
  linarith only [B.pure_cost R D₀ key,B.mixed_cost R D₀ key hk,B.group_cost]

theorem actual_cost [Nonempty V] (hk : Latest g P h key) :
    B.priceBill key ≤ 2*u*(g.bill F-g.volume h P)-k*Y +
      p*(183*ε*g.bill F +14*a.lost B.menu) := by
  obtain ⟨R⟩ := guarded a B.v
  obtain ⟨D₀⟩ := compare_groups a B.enough
  have hp : p*Price.a=k := prices_agree.1
  linarith only [mul_le_mul_of_nonneg_left (B.all_rows R D₀ key hk) p_pos.le,
    B.high_ledger R D₀ key,congrArg (·*Y) hp]

end Brief

omit tune in
theorem all_paid (g : Net V E D) (cfg : Setup) (A : Price.Atlas) : Every g cfg A := by
  intro _ _ P F h Y T a B key hk
  have hl : 0 ≤ a.lost B.menu := by
    apply sum_nonneg
    intro i _
    split
    · exact g.public_nn ..
    exact le_rfl
  unfold target
  linarith only [B.actual_cost key hk,mul_nonneg p_pos.le hl,
    mul_nonneg p_pos.le (mul_nonneg eps_pos.le (g.bill_nn F))]
end
end R67.Era.Season.Scene

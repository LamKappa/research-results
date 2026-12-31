import RP.SF167.MixedIncome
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


def supplement (D₀ : Comparison a cfg) (i : Mask D) : ℚ :=
  if i ∈ D₀.lostRows then 2 else 0
def carry (D₀ : Comparison a cfg) (i : Mask D) :=
  B.anchorRevenue D₀ i+supplement D₀ i
def ready (i : Mask D) :=
  if a.known i then ∑ J ∈ owners g P F i,(B.phase J).x else 0
def arrival (a : Scene g P F h Y T) (b : Occ V E) :=
  (1-Price.Q)*∑ J,waiting a J b
def raw (i : Mask D) (b : Occ V E) :=
  norm (weight g F b) + r*B.refundPart i b + (B.move i-B.s i*B.v i)
def service (D₀ : Comparison a cfg) (i : Mask D) (b : Occ V E) :=
  B.raw i b+B.carry D₀ i+B.extraCash b+arrival a b+B.ready i

theorem ready_ge (i : Mask D) : 0 ≤ B.ready i := by
  unfold ready
  split
  · exact sum_nonneg fun J _ => (B.timing J).x
  exact le_rfl
theorem carry_nn (hi : i ∈ g.labels P h) : 0≤B.carry D₀ i :=
  add_nonneg (B.anchor_nn D₀ hi) (by unfold supplement;split <;> norm_num)
omit [Fintype E] [DecidableEq D] in
theorem arrived_nn (a : Scene g P F h Y T) (b) : 0≤arrival a b := by
  apply mul_nonneg (by norm_num [Price.Q,Price.grid])
  exact sum_nonneg fun _ _ => by unfold waiting;split <;> norm_num
theorem extras_ge (b) : 0 ≤ B.extraCash b := receipt_nn B.nonneg _ _

theorem from_other (hm : mixed g P F i) :
    (∑ J,B.sentFunds R J i) = total (timesOf g T i) (arrival a)+
      B.ready i*g.publicTime P h i := by
  have hp (J) : i ∉ a.pureWords J := fun h => no_mix (mem_filter.mp h).2.2 hm
  have hy (J) : i ∉ young a J := fun h => no_mix (mem_filter.mp h).2.1 hm
  unfold arrival
  simp only [sentFunds,hp,hy,ite_false,zero_add,add_zero,sum_add_distrib,←mul_sum,
    total.scale,total.all]
  congr 1
  unfold ready
  by_cases hk : a.known i
  · rw [ite_eq_left hk,sum_mul]
    have he : owners g P F i = univ.filter fun J => J ∈ owners g P F i := by ext;simp
    conv_rhs => rw [he,sum_filter]
    apply sum_congr rfl
    intro J _
    unfold openMixed
    have hq : 1<(owners g P F i).card := hm
    simp only [hk,hq,true_and,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  simp [openMixed,hk]

theorem mixed_total (hk : Latest g P h key) (hi : i ∈ g.labels P h)
    (hm : mixed g P F i) :
    total (timesOf g T i) (B.service D₀ i) ≤ B.inflow R D₀ key i+
      supplement D₀ i*g.publicTime P h i := by
  unfold inflow netRow service raw
  rw [B.from_other R hm]
  simp only [total.add,total.scale,total.amount a.clock,carry]
  linarith only [mul_le_mul_of_nonneg_left (B.rate_floor key hm hi hk) r_pos.le]

theorem loan_yes (hm : mixed g P F i) (hk : a.known i) :
    B.move i = -(B.base i).loan (B.state i) := by
  rw [B.move_mixed hm,ite_eq_left hk,sub_zero]
theorem loan_no (hm : mixed g P F i) (hk : ¬a.known i) :
    B.move i = -(B.base i).loan (B.state i) -
     (B.base i).grant (B.state i) (Pricing.fraction g P h i) := by
  rw [B.move_mixed hm,ite_eq_right hk]

end Brief
end
end R67.Era.Season.Scene

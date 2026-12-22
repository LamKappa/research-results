import RP.SF167.BriefLeak
import RP.SF167.ChamberCost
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


theorem at_interval (ht : t ∈ T) :
    Price.a*groupCharge g t+
      (∑ J ∈ aliveOwners g P F t,2*B.adjust J)*t.len ≤
      (∑ J,B.load J t)*t.len+(∑ J,leakage a t J)*t.len+
      3*(∑ C ∈ clusters g t,gap g P F T a.scale a.shift t C*t.len) := by
  have hh := sum_le_sum fun C (hc : C ∈ clusters g t) => B.chamber_cost ht hc
  rw [sum_add_distrib,sum_add_distrib,split_chambers a.clock ht,split_chambers a.clock ht,
    ←mul_sum (a:=3)] at hh
  have hh' := sum_le_sum_of_subset_of_nonneg (subset_univ (aliveOwners g P F t))
    (fun J _ _ => add_nonneg (B.load_nn J t) (leak_nn a t J))
  rw [sum_add_distrib (f:=fun J => B.load J t) (s:=univ)] at hh'
  rw [group_total,sum_const,nsmul_eq_mul,←sum_mul]
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [mul_le_mul_of_nonneg_right hh t.pos.le,mul_le_mul_of_nonneg_right hh' t.pos.le]

theorem all_attached :
    (∑ t ∈ T,(∑ J ∈ aliveOwners g P F t,2*B.adjust J)*t.len)=B.attached := by
  simp only [aliveOwners,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,attached]
  apply sum_congr rfl
  intro J _
  rw [age,mul_left_comm, mul_sum, mul_sum]
  simp only [sum_filter,mul_assoc]

theorem group_cost :
    Price.a*Y+B.attached ≤ B.pureTotal+total (book g T) B.claim+10*ε*g.bill F := by
  have hh := sum_le_sum fun t (ht : t ∈ T) => B.at_interval ht
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    B.all_attached,B.requests,a.clock.bill] at hh
  have hg := a.missed
  unfold totalGap at hg
  linarith only [hh,hg,leak_total a,mul_le_mul_of_nonneg_right B.small_time.2 (g.bill_nn F)]

end Brief
end
end R67.Era.Season.Scene

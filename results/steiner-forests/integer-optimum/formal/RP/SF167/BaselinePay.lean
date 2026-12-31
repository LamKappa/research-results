import RP.SF167.RowIncome
import RP.SF167.RealBill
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
def norm (n : ℕ) := Price.w+((n:ℚ)-2)*Price.C

omit tune in
theorem one_norm : norm 1 = -1 := by norm_num [norm,Price.C,Price.w,Price.grid]
omit tune in
theorem two_norm : norm 2=Price.w := by norm_num [norm]
omit tune in
theorem norm_monotone {n m : ℕ} (h : n≤m) : norm n ≤ norm m :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr h) _)
    (by norm_num [Price.C,Price.grid]))

omit [Fintype E] [DecidableEq D] in
theorem unit_volume (a : Scene g P F h Y T) :
    total (book g T) (fun _ => (1:ℚ))=g.volume h P := by
  have hv := total.row a.clock (fun _ => 1)
  simp only [one_mul,Net.labels_sum a.history] at hv
  exact hv

omit [Fintype E] [DecidableEq D] in
theorem norm_bound (a : Scene g P F h Y T) :
    p*(total (book g T) (fun b => norm (weight g F b))+g.bill F) ≤
      2*u*(g.bill F-g.volume h P) := by
  have hv := whole_price F a.clock a.history
  have h₁ : 0 ≤ 2*u-p := by norm_num [u,p]
  have he : p*Price.C ≤ 2*u-p := by norm_num [Price.C,Price.grid,p,u]
  have hx : Price.C=Price.w+1 := Price.constants.1
  have h₀ := total.le (A:=book g T) (f:=fun b => p*norm (weight g F b))
    (j':=fun b => (2*u-p)*(weight g F b:ℚ) - 2*u*(1:ℚ)) (by
      intro b hb
      have hh := width_positive a hb
      have hg := mul_le_mul_of_nonneg_right he (show 0 ≤ (weight g F b:ℚ)-1 from
        sub_nonneg.mpr (Nat.one_le_cast.mpr hh))
      unfold norm
      linarith only [hg,congrArg (p*·) hx])
  rw [total.scale,total.sub,total.scale,total.scale,unit_volume a] at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_left hv h₁]

def netRow (i : Mask D) :=
  total (timesOf g T i) (fun b => norm (weight g F b)) +
  r*B.v i*flatRate g P F T key i + (B.move i - B.s i*B.v i)*g.publicTime P h i

def inflow (i : Mask D) :=
  B.netRow key i + B.anchorRevenue D₀ i*g.publicTime P h i +
  total (timesOf g T i) B.extraCash + ∑ J,B.sentFunds R J i

theorem checks_paid :
    (∑ i ∈ g.labels P h,total (timesOf g T i) B.extraCash) =
      ∑ i ∈ g.labels P h, r*B.v i*(∑ b ∈ book g T,extras g P F h T a.paths b i) := by
  rw [←total.split a.clock]
  unfold total
  simp only [extraCash,receiptValue,mul_sum,sum_mul]
  rw [sum_comm (s:=book g T)]
  apply sum_congr rfl
  intro i hi
  refine sum_congr rfl fun b hb => ?_
  by_cases hx : receiver g P F h T a.paths b i
  · simp [extras,payees,hx];ring
  simp [extras,payees,hx]

theorem sources :
    p*(∑ i ∈ g.labels P h,(B.netRow key i+total (timesOf g T i) B.extraCash)) +
      B.priceBill key =
    p*(total (book g T) (fun b => norm (weight g F b))+
      ∑ i ∈ g.labels P h,B.move i*g.publicTime P h i) := by
  rw [sum_add_distrib,B.checks_paid,total.split a.clock]
  simp only [priceBill,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  unfold netRow cash
  rw [←mul_sum]
  ring

theorem purchases [Nonempty V] :
    (∑ i ∈ g.labels P h,(B.anchorRevenue D₀ i*g.publicTime P h i+∑ J,B.sentFunds R J i)) ≤
       g.bill F+114*ε*g.bill F := by
  rw [sum_add_distrib,sum_comm (s:=g.labels P h) (t:=univ)]
  simp only [B.assembled R,sum_sub_distrib]
  linarith only [B.global_cost R D₀ B.small_time.2]

theorem high_ledger [Nonempty V] :
    p*(∑ i ∈ g.labels P h,B.inflow R D₀ key i)+B.priceBill key ≤
      2*u*(g.bill F-g.volume h P) + p*(121*ε*g.bill F+4*a.lost B.menu) := by
  have he := B.sources key
  have ht := B.purchases R D₀
  have hm := B.movement
  simp only [inflow,sum_add_distrib] at he ht ⊢
  linarith only [he,norm_bound a,mul_le_mul_of_nonneg_left ht p_pos.le,
    mul_le_mul_of_nonneg_left hm p_pos.le]

end Brief
end
end R67.Era.Season.Scene

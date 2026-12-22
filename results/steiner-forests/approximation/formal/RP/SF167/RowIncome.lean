import RP.SF167.NetTransfer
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


def basicPay (J : Finset V) (i : Mask D) :=
  let n := nonSingle g F T i
  let x := B.reward i
  let h₀ := finalMask g P F T J
  let V := B.phase J
  V.x*(g.publicTime P h i+n) +
    B.biasTime J*(if i=h₀ then x+n else averageSaving g P F h T i) +
    V.z*(if i=h₀ then x+n else if i ∈ a.designated B.v J then x else 0)
def youngPay (J : Finset V) (i : Mask D) :=
  (B.counts R J i).supportCash (B.kind i) (B.state i) (B.s i) (Pricing.fraction g P h i)
def sentFunds (J : Finset V) (i : Mask D) :=
    (if i ∈ young a J then B.youngPay R J i else 0) +
    (1-Price.Q)*total (timesOf g T i) (waiting a J) +
    (B.phase J).x*(openMixed a J i*g.publicTime P h i) +
    (if i ∈ a.pureWords J then B.basicPay J i -
       (2*Price.omega₀*more g F T i + total (timesOf g T i) B.extraCash) else 0)

omit [DecidableEq D] tune in
theorem head_sum {S : Finset (Mask D)} {i : Mask D} (hi : i ∈ S) (q : ℚ)
    (f : Mask D → ℚ) :
    (∑ j ∈ S, if j=i then q else f j) = q+∑ j ∈ S.erase i,f j := by
  rw [← add_sum_erase S _ hi,ite_eq_left rfl]
  exact congrArg (q+·) (sum_congr rfl fun _ hj => ite_eq_right (mem_erase.mp hj).1)

omit [DecidableEq D] tune in
theorem filter_down {I S : Finset (Mask D)} {f : Mask D → ℚ} (hs : S ⊆ I) :
    (∑ i ∈ I,if i ∈ S then f i else 0) = ∑ i ∈ S,f i := by
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]

theorem ordinary_split (J : Finset V) :
    B.biasTime J * (∑ i ∈ a.pureWords J, if i=finalMask g P F T J then
        B.reward i+nonSingle g F T i else averageSaving g P F h T i) =
      B.biasTime J*B.oddReturn J := by
  let H := finalMask g P F T J
  by_cases hs : 0 < (B.phase J).y
  · have hi := head_basic (a:=a) (B.shrink_ok hs).1
    have hx := head_sum hi (B.reward H + nonSingle g F T H) (averageSaving g P F h T)
    rw [←show (∑ i ∈ a.pureWords J, if i=H then B.reward i+nonSingle g F T i
         else averageSaving g P F h T i) = B.oddReturn J from by
           apply Eq.trans _ hx
           apply sum_congr rfl
           intro i _
           split
           next h => rw [h]
           rfl]
  have hx := B.timing J
  have he : B.biasTime J=0 := by
    unfold biasTime;linarith only [hx.z,hx.sub,le_of_not_gt hs]
  rw [he,zero_mul,zero_mul]

theorem upgrade_split (J : Finset V) :
    (B.phase J).z * (∑ i ∈ a.pureWords J, if i=finalMask g P F T J then B.reward i+nonSingle g F T i
      else if i ∈ a.designated B.v J then B.reward i else 0) =
      (B.phase J).z*B.upgradedReturn J := by
  let H := finalMask g P F T J
  rcases (B.timing J).z.eq_or_lt with he|he
  · rw [←he,zero_mul,zero_mul]
  have hi := head_basic (a:=a) (B.upgrades (Or.inl he)).1.1
  have hx := head_sum hi (B.reward H+nonSingle g F T H)
      (fun i => if i ∈ a.designated B.v J then B.reward i else 0)
  have hs : a.designated B.v J ⊆ otherBasic a J := fun _ hi => B.design_basic hi
  unfold otherBasic at hs
  rw [filter_down (f:=B.reward) hs] at hx
  apply congrArg ((B.phase J).z*·)
  apply Eq.trans _ hx
  apply sum_congr rfl
  intro i _
  split
  next h => rw [h]
  rfl

theorem records (J : Finset V) :
    total (book g T) (B.wallet J)=∑ i ∈ a.pureWords J, total (timesOf g T i) B.extraCash := by
  have hl : a.pureWords J ⊆ g.labels P h := filter_subset ..
  rw [total.split a.clock,←filter_down hl]
  apply sum_congr rfl
  intro i _
  split
  next h => exact total.eq fun _ hh => ite_eq_left ((mem_times.mp hh).2.symm ▸ h)
  next h => exact sum_eq_zero fun b hb => by simp [wallet,(mem_times.mp hb).2,h]

theorem assembled (J : Finset V) :
    ∑ i ∈ g.labels P h,B.sentFunds R J i =
      B.assignedFunds R J-(2*Price.omega₀*excess a J+B.readyFunds J) := by
  have hv : a.pureWords J ⊆ g.labels P h := filter_subset ..
  have hh : young a J ⊆ g.labels P h := filter_subset ..
  have ht : (∑ i ∈ g.labels P h,total (timesOf g T i) (waiting a J)) = slack a J :=
    (total.split a.clock _).symm
  unfold sentFunds
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,filter_down hh,←mul_sum,ht,←mul_sum,
    filter_down hv,sum_sub_distrib,sum_add_distrib,←mul_sum,←spare_high,←B.records J]
  have hp : ∑ i ∈ a.pureWords J,B.basicPay J i =
      (B.phase J).x*(∑ i ∈ a.pureWords J,(g.publicTime P h i+nonSingle g F T i))+
        B.biasTime J*B.oddReturn J+(B.phase J).z*B.upgradedReturn J := by
    simp only [basicPay,sum_add_distrib,←mul_sum]
    rw [B.ordinary_split,B.upgrade_split]
  rw [hp]
  unfold assignedFunds emptyDue readyFunds wholeEarly youngPay
  ring
end Brief
end
end R67.Era.Season.Scene

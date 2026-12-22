import RP.SF167.OddRevenue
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


def lostPure (a : Scene g P F h Y T) (J : Finset V) (b : Occ V E) :=
  if letter g b ∈ a.pureWords J then
    1+(if weight g F b=1 then (0:ℚ) else 1) else 0
def openMixed (a : Scene g P F h Y T) (J : Finset V) (i : Mask D) :=
  if a.known i ∧ 1 < (owners g P F i).card ∧ J ∈ owners g P F i then (1:ℚ) else 0
def emptyDue (a : Scene g P F h Y T) (J : Finset V) :=
  (∑ i ∈ a.pureWords J,(g.publicTime P h i+nonSingle g F T i))+
    ∑ i ∈ g.labels P h,openMixed a J i*g.publicTime P h i

omit [Fintype E] [DecidableEq D] in
theorem idle_sum (a : Scene g P F h Y T) (J : Finset V) :
    total (book g T) (fun b => lostPure a J b+openMixed a J (letter g b)) = emptyDue a J := by
  rw [total.add,total.row a.clock,emptyDue,total.split a.clock]
  apply congrArg (·+_)
  have hs : a.pureWords J ⊆ g.labels P h := filter_subset ..
  rw [←inter_eq_right.mpr hs,←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hv : i ∈ a.pureWords J
  · rw [ite_eq_left hv,←one_mul (g.publicTime P h i),←total.amount a.clock,nonSingle,←total.add]
    exact total.eq fun b hb => by rw [lostPure,(mem_times.mp hb).2,ite_eq_left hv]
  rw [ite_eq_right hv]
  exact sum_eq_zero fun b hb => by simp [lostPure,(mem_times.mp hb).2,hv]

theorem spare_trivial (hb : b ∈ book g T) :
    B.wantAt R m J b ≤ (weight g (tree g P F J) b:ℚ) := by
  have hp := (B.want_pos R hb m J).2
  by_cases h₀ : 2 ≤ weight g (tree g P F J) b
  · exact hp.trans (by exact_mod_cast h₀)
  unfold wantAt
  split
  next he =>
    have hx := (B.bounded R (U:=b.2) (listed a.clock hb) J m).2
    by_cases hw : weight g F b≤2
    · have h₁ := B.resides R hb he.1 hw
      rw [own_width h₁] at h₀ ⊢
      have hv := width_positive a hb
      have hz : weight g F b=1 := by omega
      rw [hz,Nat.cast_one]
      have ht : B.band R J b.2=.one := ite_eq_left hz
      rw [ht] at hx
      exact hx
    have ht : B.band R J b.2=.many := by
      unfold band classify
      unfold weight at hw
      split_ifs <;> first | omega | rfl
    rw [ht] at hx
    exact hx.trans (show (0:ℚ) ≤ _ from Nat.cast_nonneg _)
  split
  next hu => rw [hu.2.2.2,Nat.cast_one]
  exact Nat.cast_nonneg _

theorem idle_part (hb : b ∈ book g T) (J : Finset V) (m : Mode) :
    B.wantAt R m J b + (lostPure a J b+openMixed a J (letter g b)) ≤
      (weight g (tree g P F J) b:ℚ) + 2*cushion a J b := by
  by_cases hk : a.known (letter g b)
  · have h₀ : ¬ a.early (letter g b) J := by
      intro h
      exact h.2 ⟨hk,by rw [h.1,card_singleton]⟩
    have h₁ : ¬stranded a J b := fun h => h.1.2 (hk _ h.1.1)
    rw [wantAt,ite_eq_right h₀,ite_eq_right (fun he => h₁ he.2),zero_add]
    by_cases he : letter g b ∈ a.pureWords J
    · have ho := (mem_filter.mp he).2.2
      have hl : ¬ (a.known (letter g b) ∧ 1 < (owners g P F (letter g b)).card ∧
          J ∈ owners g P F (letter g b)) := by simp [ho]
      rw [openMixed,ite_eq_right hl,add_zero,lostPure,ite_eq_left he,cushion]
      by_cases hq : weight g F b ≤ 2
      · rw [own_width (B.resides R hb ho hq),ite_eq_right (show ¬(letter g b ∈ a.pureWords J ∧ 2<weight g F b) from fun h => hq.not_gt h.2)]
        have hn := width_positive a hb
        rcases (by omega : weight g F b=1 ∨ weight g F b=2) with h|h <;> norm_num [h]
      rw [ite_eq_left (And.intro he (lt_of_not_ge hq))]
      split <;> linarith only [Nat.cast_nonneg (α:=ℚ) (weight g (tree g P F J) b)]
    rw [lostPure,ite_eq_right he,zero_add]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (cushion_nn ..))
    unfold openMixed
    split
    next h => exact Nat.one_le_cast.mpr (crossed a.clock a.minimal hb h.2.2)
    exact Nat.cast_nonneg _
  have he : letter g b ∉ a.pureWords J := fun h => hk (mem_filter.mp h).2.1.1
  simp only [lostPure,openMixed,ite_eq_right he,hk,false_and,ite_false,add_zero]
  exact le_add_of_le_of_nonneg (B.spare_trivial R hb) (mul_nonneg (by norm_num) (cushion_nn ..))

theorem cap_lo (J) :
    g.bill (tree g P F J) ≤ B.capital R J := by
  have he : 0 ≤ B.expenses R J := total.nn fun _ _ => B.loss_nn ..
  unfold capital
  exact le_trans (le_trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) eps_pos.le) p_pos.le) (g.bill_nn _)))
    (le_add_of_nonneg_right he)) (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) B.fee) p_pos.le))

theorem idle_bound (J : Finset V) :
    B.smooth R J + emptyDue a J ≤ B.capital R J + 2*excess a J := by
  let m := style true (B.runBest R) J
  have hv := total.le (A:=book g T) fun _ h => B.idle_part R h J m
  rw [total.add,idle_sum,total.add,total.scale] at hv
  rw [← B.better R]
  exact hv.trans (add_le_add ((whole_price _ a.clock a.history).trans (B.cap_lo R J)) le_rfl)
end Brief
end
end R67.Era.Season.Scene

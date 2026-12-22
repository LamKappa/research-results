import RP.SF167.PriceReserve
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


def pureSlot (J : Finset V) (b : Occ V E) :=
  if letter g b ∈ a.pureWords J then B.seat J b else 0
def spent (J : Finset V) :=
  ∑ i ∈ a.pureWords J,reservePrice a B.menu J i
def pureTotal :=
  ∑ J, total (book g T) (B.pureSlot J)
def attached :=
  ∑ J,B.adjust J*(2*age g P F T J)

theorem slot_total (J : Finset V) :
    (∑ i ∈ a.pureWords J,B.due J i) = total (book g T) (B.pureSlot J) := by
  have hs : a.pureWords J ⊆ g.labels P h := filter_subset ..
  rw [total.split a.clock,←filter_down hs]
  apply sum_congr rfl
  intro i _
  split
  next he =>
    exact total.eq fun b hb => by rw [pureSlot,(mem_times.mp hb).2,ite_eq_left he]
  next he =>
    symm;apply sum_eq_zero
    exact fun b hb => by simp [pureSlot,(mem_times.mp hb).2,he]

theorem offset_total (J : Finset V) :
    (∑ i ∈ a.pureWords J,B.levy J i) = B.adjust J*(2*age g P F T J) := by
  by_cases hc : chosenLast g P F h T J
  · simp only [levy,sum_ite_eq,ite_eq_left (head_basic (a:=a) hc)]
    exact B.credit_time hc
  simp [levy,(B.adjust_off hc).1,(B.adjust_off hc).2]

theorem same_owner_rows (J : Finset V) :
    (∑ i ∈ a.pureWords J,B.inflow R D₀ key i) ≤
      ∑ i ∈ exclusive g P F h J,B.inflow R D₀ key i := by
  have hs : a.pureWords J ⊆ exclusive g P F h J :=
    fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩
  apply sum_le_sum_of_subset_of_nonneg hs
  intro i hi hn
  obtain ⟨hh,hJ⟩ := mem_filter.mp hi
  exact B.early_income R D₀ key
    (mem_filter.mpr ⟨hh,hJ,fun hb => hn (mem_filter.mpr ⟨hh,hb,hJ⟩)⟩)

theorem pure_owner (J : Finset V) :
    total (book g T) (B.pureSlot J) - B.adjust J*(2*age g P F T J) ≤
      (∑ i ∈ exclusive g P F h J, B.inflow R D₀ key i)+B.spent J := by
  rw [←B.slot_total,←B.offset_total,←sum_sub_distrib]
  have hv := sum_le_sum (s:=a.pureWords J) (fun _ hi => B.charged hi)
  rw [sum_add_distrib] at hv
  exact hv.trans (add_le_add
    ((sum_le_sum (fun _ hi => B.basic_bound R D₀ key hi)).trans (B.same_owner_rows R D₀ key J)) le_rfl)

def gapPaid (J : Finset V) :=
  ∑ i ∈ a.pureWords J, if i ∉ B.menu.enabled then 10*g.publicTime P h i else 0

theorem lost_one (J : Finset V) :
    B.spent J ≤ B.gapPaid J+80*ε*age g P F T J := by
  unfold spent reservePrice
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  by_cases he : chosenLast g P F h T J
  · let S := (a.pureWords J).filter (fun i => chosenLast g P F h T J ∧ briefTime g P F h T J i)
    have ht : S ⊆ lastPool g P F T J := fun _ h => (mem_filter.mp h).2.2.1
    have h₀ : (S.card:ℚ)≤8 := by
      exact_mod_cast (card_le_card ht).trans (small_rank a.clock (qualified a.clock he).1).2
    rw [← sum_filter]
    have hh := sum_le_sum (s:=S) (fun _ h => mul_le_mul_of_nonneg_left
      (mem_filter.mp h).2.2.2.le (by norm_num : (0:ℚ) ≤ 10))
    rw [sum_const,nsmul_eq_mul] at hh
    apply hh.trans
    linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg eps_pos.le (age_nn g P F T J))]
  simp only [he,false_and,ite_false,sum_const_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) eps_pos.le) (age_nn ..)

theorem gap_paid : (∑ J,B.gapPaid J) = 10*a.lost B.menu := by
  simp only [gapPaid,pureWords,sum_filter]
  rw [sum_comm,lost,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hb : a.basic i
  · obtain ⟨J,hJ⟩ := card_eq_one.mp hb.2
    rw [sum_eq_single_of_mem J (mem_univ _)]
    · simp [hb,hJ,mul_ite]
    intro K _ hn
    exact ite_eq_right fun he => hn (singleton_inj.mp (he.2.symm.trans hJ))
  simp [hb]

theorem pure_cost :
    B.pureTotal - B.attached ≤
      (∑ J,∑ i ∈ exclusive g P F h J,B.inflow R D₀ key i)+
        10*a.lost B.menu+40*ε*g.bill F := by
  have he := sum_le_sum (s:=univ) fun J _ => B.pure_owner R D₀ key J
  have ht := sum_le_sum (s:=univ) fun J _ => B.lost_one J
  rw [sum_sub_distrib,sum_add_distrib] at he
  rw [sum_add_distrib,B.gap_paid,←mul_sum] at ht
  have hx := total_ages a.clock a.minimal a.history
  unfold pureTotal attached
  linarith only [he,ht,mul_le_mul_of_nonneg_left hx eps_pos.le]

end Brief
end
end R67.Era.Season.Scene

import RP.SF165.Sale.PriceGrowth
/- Adapted for C21 from RP/SF167/PriceSale.lean, SHA-256 71583998618c063c0b847547822f4b5dc160241418ffdc7efc93b461773f1928. -/
namespace R65.Sale.Desk
open Finset
noncomputable section
variable {I X : Type} (m : Desk I) {s w : I → ℚ} {t : Trade I X}

theorem original_gain (he : m.used s t) :
    t.cost ≤ m.revenue (m.shown s) t := by
  apply le_of_mul_le_mul_left _ phys_pos
  apply he.2.2.2.2.le.trans
  rw [revenue,mul_sum]
  apply sum_le_sum
  intro i hi
  have h := he.2.2.2.1 _ hi
  unfold award at *
  rw [max_eq_right (by have := lt_max_iff.mp h; linarith [this.resolve_left (lt_irrefl _)])]
  linarith only [m.tol_pos]

theorem internal_gain (he : m.used s t) : t.cost ≤ m.revenue s t := by
  apply (m.original_gain he).trans
  exact sum_le_sum fun _ hi => mul_le_mul_of_nonneg_right
    (min_le_right _ _) (m.positive _ (he.1 hi)).le

theorem cap_income (he : m.used s t) : t.cost ≤ quoteCap*∑ i ∈ t.names, m.y i := by
  apply (m.original_gain he).trans
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (m.cap_range i).2) (m.positive _ (he.1 hi)).le

theorem can_drop (he : m.used s t) {i} (hi : i ∈ t.names) : m.step ≤ s i := by
  have ha := he.2.2.2.1 i hi
  unfold award at ha
  have hv := (lt_max_iff.mp ha).resolve_left (lt_irrefl _)
  have hy := m.positive i (he.1 hi)
  have hu : 0 ≤ m.shown s i := le_of_not_ge (by
    intro hx
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos phys_pos.le hx) hy.le
    linarith only [hh,m.tol_pos,hv])
  apply le_trans _ (min_le_right (m.cap i) (s i))
  apply le_of_mul_le_mul_right _ hy
  rw [m.tol_eq] at hv
  have h := mul_le_mul_of_nonneg_left (m.below (he.1 hi)) m.step_pos.le
  have hp := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hu phys_le) hy.le
  change m.step*m.y i ≤ m.shown s i * m.y i
  linarith only [hp,hv,h,mul_nonneg m.step_pos.le hy.le]

variable [DecidableEq I]
def drop (m : Desk I) (s : I → ℚ) (t : Trade I X) (i : I) :=
  if i ∈ t.names then s i - m.step else s i
theorem drop_valid (hs : pricesOK m s) (he : m.used s t) :
    pricesOK m (m.drop s t) := by
  intro i hi
  unfold drop
  split
  · next hh => exact ⟨sub_nonneg.mpr (m.can_drop he hh),
      (sub_le_self _ m.step_pos.le).trans (hs i hi).2⟩
  exact hs i hi

theorem drop_sum (t : Trade I X) (s c : I → ℚ) (hr : t.names ⊆ m.keys) :
    (∑ i ∈ m.keys, m.drop s t i*c i) =
      (∑ i ∈ m.keys, s i*c i)-m.step*(∑ i ∈ t.names, c i) := by
  have h : t.names=m.keys.filter (· ∈ t.names) := by ext; simp; exact fun hr' => hr hr'
  rw [show m.step*(∑ i ∈ t.names, c i)=
      ∑ i ∈ m.keys, m.step*(if i ∈ t.names then c i else 0) by
       rw [←mul_sum,←sum_filter,←h]]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold drop
  split <;> ring

def saleCharge := p*m.step^2*m.Y

theorem drop_total (he : m.used s t) (w : I → ℚ) :
    p*m.pot (m.drop s t) w + 2*m.step*(p*t.cost-J*share w t) ≤
      p*m.pot s w + m.saleCharge := by
  have hh : ∀ i ∈ m.keys, p*m.part (m.drop s t) w i +
      2*m.step*(if i ∈ t.names then p*(s i*m.y i)-J*w i else 0) ≤
        p*m.part s w i + p*m.step^2*m.y i := by
    intro i hi
    unfold part drop
    split
    · rw [J_eq];apply le_of_eq; ring
    have hu := mul_nonneg (mul_nonneg p_pos.le (sq_nonneg m.step)) (m.positive i hi).le
    linarith only [hu]
  have ht := sum_le_sum hh
  have hn : m.keys.filter (· ∈ t.names) = t.names :=
    by ext i; simp; exact fun h => he.1 h
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_filter,hn,
    sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum] at ht
  unfold pot saleCharge Y share
  apply le_trans _ ht
  have ht' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (m.internal_gain he) p_pos.le) m.step_pos.le
  unfold revenue at ht'
  linarith only [ht']

end
end R65.Sale.Desk

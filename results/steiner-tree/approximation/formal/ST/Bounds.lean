import ST.Target

namespace ST
/- Both endpoints are rational. The analytic input is the integrated
finite geometric series at x=1/3 with the remaining series bounded above. -/
set_option maxHeartbeats 1500000 in
theorem log4_enclosure :
    1386294361119 / 1000000000000 < Real.log 4 ∧
    Real.log 4 < 138629436113 / 100000000000 := by
  have l := Real.sum_range_le_log_div (x := 1/3) (by norm_num) (by norm_num) 12
  have u := Real.log_div_le_sum_range_add (x := 1/3) (by norm_num) (by norm_num) 12
  have h : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ] at l u
  constructor <;> linarith

theorem factor_bounds :
    1 < factor ∧ factor < 138499114 / 100000000 ∧ factor < 277/200 := by
  obtain ⟨lo,hi⟩ := log4_enclosure
  unfold factor
  norm_num
  constructor
  · linarith
  constructor <;> linarith

theorem strict_cost {x l o : ℝ} (cost : x ≤ factor*l) (relax : l ≤ o) :
    (0 < o → x < (277/200)*o) ∧ (o = 0 → x ≤ 0) := by
  obtain ⟨lo,_,hi⟩ := factor_bounds
  have h := cost.trans (mul_le_mul_of_nonneg_left relax (zero_le_one.trans lo.le))
  exact ⟨fun hp => h.trans_lt (mul_lt_mul_of_pos_right hi hp),
    fun he => by simpa only [he,mul_zero] using h⟩
end ST

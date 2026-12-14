import OBP.Model

/-! Select the initial stock and grid from the desired asymptotic violation. -/

namespace OBP

noncomputable def rate (q : ℝ) := 16/7 - 12*q

theorem params (r C : ℝ) (m : ℕ) (hr : r < 16/7) :
    ∃ (N M : ℕ) (q : ℝ), 0 < q ∧ q ≤ 1/39 ∧ 1/3 = (N:ℝ)*q ∧
      (3*(M:ℝ))*q ≤ 1 ∧ r < rate q ∧ m ≤ M ∧ 40 + 7 * max C 0 ≤ (M:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (m:ℝ) (40 + 7 * max C 0))
  obtain ⟨hm,hC⟩ := max_lt_iff.mp hM
  obtain ⟨N,hN⟩ := exists_nat_gt (max (M:ℝ) (max 13 (4/(16/7-r))))
  obtain ⟨hMN,h'⟩ := max_lt_iff.mp hN
  obtain ⟨h13,hd⟩ := max_lt_iff.mp h'
  have hp : 0 < 3*(N:ℝ) := by linarith
  refine ⟨N,M,1/(3*(N:ℝ)), div_pos one_pos hp, ?_, ?_, ?_, ?_, ?_, hC.le⟩
  · rw [div_le_iff₀ hp]
    linarith
  · rw [← mul_div_assoc, eq_div_iff hp.ne']
    ring
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  · rw [rate, lt_sub_comm, ← mul_div_assoc, div_lt_iff₀ hp]
    linarith [(div_lt_iff₀ (sub_pos.mpr hr)).mp hd]
  · exact_mod_cast hm.le

end OBP

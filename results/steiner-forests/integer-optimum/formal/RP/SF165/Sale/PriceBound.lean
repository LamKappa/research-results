import RP.SF165.Sale.PriceHistory
/- Adapted for C21 from RP/SF167/PriceBound.lean, SHA-256 88db45863bd0136cea33d17dfe2259fcd2396411eed91544ff9a502d7c328c38. -/
namespace R65.Sale.Desk
open Finset
noncomputable section
variable {I X : Type} [DecidableEq I] {m : Desk I} {g : Server I X}
  {w : I → ℚ} {B : ℚ} {allowed : Trade I X → Prop}

theorem count_bound (hc : m.Correct g w B allowed) :
    ((m.sales g).length:ℚ) ≤ m.rounds*m.size*massCap := by
  obtain ⟨hs,he⟩ := finish_run hc
  unfold sales
  have ht := spent_le hs
  rw [he] at ht
  exact ht

theorem allowed_sales (hc : m.Correct g w B allowed) :
    ∀ t ∈ m.sales g, allowed t := (finish_run hc).1.authorized

theorem demand_cap (hc : m.Correct g w B allowed) {i : I} (hi : i ∈ m.keys) :
    asked i (m.sales g) / m.rounds ≤ massCap := by
  obtain ⟨hs,he⟩ := finish_run hc
  have ht := hs.met i hi
  rw [he] at ht
  apply (div_le_iff₀ m.rounds_Q).mpr
  apply le_of_mul_le_mul_left _ m.step_pos
  unfold sales
  linarith only [ht,(hs.valid i hi).1]

theorem cost_cap (hc : m.Correct g w B allowed) :
    totalCost (m.sales g) / m.rounds ≤ quoteCap*massCap*m.Y := by
  obtain ⟨hs,he⟩ := finish_run hc
  have ht := hs.cap
  rw [he] at ht
  have hsum := sum_nonneg (s:=m.keys) fun i hi =>
    mul_nonneg (hs.valid i hi).1 (m.positive i hi).le
  apply (div_le_iff₀ m.rounds_Q).mpr
  apply le_of_mul_le_mul_left _ m.step_pos
  unfold sales
  linarith only [ht,mul_nonneg posQ.le hsum]

omit [DecidableEq I] in
theorem start_error (m : Desk I) :
    p*ceiling^2*m.Y ≤ 2*m.step*m.rounds*(2*ε*m.Y) := by
  have hu : p*ceiling^2 ≤ 4*refundCap^2 := by
    unfold ceiling
    rw [mul_pow,mul_left_comm]
    calc
      _ ≤ refundCap^2*4 := mul_le_mul_of_nonneg_left (by norm_num [p,r,Cfg.p,Cfg.r]) (sq_nonneg _)
      _ = _ := mul_comm ..
  have hl : ε^2 ≤ ε := by norm_num [ε,Cfg.ε]
  have hx := mul_le_mul_of_nonneg_left hl (mul_nonneg m.step_pos.le m.rounds_Q.le)
  rw [m.duration] at hx
  linarith only [mul_le_mul_of_nonneg_right hu m.volume.le,
    mul_le_mul_of_nonneg_right hx m.volume.le]

omit [DecidableEq I] in
theorem growth_error (m : Desk I) (B : ℚ) :
    m.growCharge B ≤ 2*m.step*(B+2*ε*m.Y) := by
  have ht := m.step_small
  have hu : p*massCap^2*m.step ≤ 2*ε := by
    have hh := mul_le_mul_of_nonneg_right (show p*massCap^2 ≤ 2 by norm_num [p,massCap,Cfg.p,Cfg.vmax]) m.step_pos.le
    linarith only [ht,hh]
  unfold growCharge
  linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg m.step_pos.le m.volume.le)]

theorem sale_error (hc : m.Correct g w B allowed) :
    (m.sales g).length*m.saleCharge ≤ 2*m.step*m.rounds*(ε*m.Y) := by
  have hv : massCap*p ≤ 4 := by norm_num [p,massCap,Cfg.p,Cfg.vmax]
  have hx : 0 ≤ m.saleCharge := mul_nonneg (mul_nonneg p_pos.le (sq_nonneg _)) m.volume.le
  apply (mul_le_mul_of_nonneg_right (count_bound hc) hx).trans
  unfold saleCharge
  have hu := mul_le_mul_of_nonneg_right hv posE.le
  have hh := congrArg (fun q => m.rounds*massCap*p*m.step*m.Y*q) m.timing
  have hr := mul_le_mul_of_nonneg_left hu
    (mul_nonneg m.rounds_Q.le (mul_nonneg m.step_pos.le m.volume.le))
  linarith only [hh,hr]

/-- The quoted error is uniform in the hidden comparison and can be
charged using its own support cost at the current prefix. -/
theorem normalized (hc : m.Correct g w B allowed) :
    p*(totalCost (m.sales g)/m.rounds) - J*(totalRefund w (m.sales g)/m.rounds)
      ≤ B + 5*ε*m.Y := by
  obtain ⟨hs,he⟩ := finish_run hc
  have hp := m.pot_bound hs.valid hc.refund
  have hx := hs.surplus
  rw [he] at hx
  have hh := sale_error hc
  unfold sales at hh ⊢
  apply le_of_mul_le_mul_right _ m.rounds_Q
  rw [sub_mul, mul_assoc p, mul_assoc J, div_mul_cancel₀ _ m.rounds_Q.ne',
      div_mul_cancel₀ _ m.rounds_Q.ne']
  apply le_of_mul_le_mul_left _ m.step_pos
  linarith only [hx,hh,m.start_error,mul_le_mul_of_nonneg_left hp p_pos.le,
    mul_le_mul_of_nonneg_left (m.growth_error B) m.rounds_Q.le]

end
end R65.Sale.Desk

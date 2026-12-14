import Param.Scale

/-! Prices for late bins, spare tiny stock, and the rounding allowance. -/
noncomputable section
namespace OBP.Param.Scale

variable {r : ℕ} {η : ℝ} (d : Scale r η)

theorem cp : ∀ _ : Scale r η, 1 < ratio r - 1 := fun g => by linarith [ratio_gt g.band.1]

theorem ap : ∀ _ : Scale r η, 0 < alpha r :=
  fun g => div_pos (mul_pos g.rpos (by positivity)) (den_pos r)

theorem alpha_lt (r : ℕ) : alpha r < 1 := by
  rw [alpha_id]
  linarith [div_pos one_pos (den_pos r)]

theorem at_price : alpha r * d.τ = ratio r - 2 := by
  change (r:ℝ)*(r+1)/den r*d.τ = 2 + r/den r - 2
  rw [div_mul_eq_mul_div,mul_assoc,d.unit,mul_one]; ring

theorem factor : ∀ _ : Scale r η, ratio r - 1 < 1 + alpha r := by
  intro g
  have h := g.rpos
  change 2 + r/den r - 1 < 1 + (r:ℝ)*(r+1)/den r
  linarith [div_lt_div_of_pos_right
    (show (r:ℝ) < r*(r+1) by nlinarith) (den_pos r)]

theorem scaled : d.γ*(1-d.u) = d.ρ-1 := div_mul_cancel₀ _ d.up.ne'

theorem gamma_hi : d.γ ≤ ratio r-1 := by
  have sc : (ratio r-1)*d.u ≤ 6*(r:ℝ)^2*(ratio r-1)*d.u := by
    have cp' : 0 < ratio r - 1 := by linarith [d.cp]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left cp'.le (by nlinarith [d.r3])) d.pos.le
  unfold γ
  rw [div_le_iff₀ d.up]
  linarith only [sc,d.slack]

theorem gamma_lo : 1 < d.γ := by
  rw [γ,lt_div_iff₀ d.up]
  linarith [d.high,d.pos]

theorem bonus_hi : d.γ-alpha r ≤ 1 := by linarith [d.gamma_hi,d.factor]

theorem bounds : d.plan.Bounds := by
  constructor <;> simp only [plan]
  · exact d.pos
  · exact d.uu.trans d.ycap
  · exact d.band.small.trans (by norm_num)
  · rintro _ rfl; exact d.ycap
  · exact div_nonneg d.tp.le d.rpos.le
  · linarith [d.gamma_lo,alpha_lt r]
  · linarith [d.low]
  · linarith [d.high]
  · exact d.scaled.ge
  · linarith [d.gamma_lo]
  · linarith [d.scaled,d.low,ratio_lt r]

theorem early_gain {x : ℝ} (hx : x ≤ d.X) :
    (ratio r-d.ρ)/2 ≤ 2-d.ρ-alpha r*(x-1) := by
  rw [d.volume] at hx
  have ha : alpha r * (3*(r:ℝ)-5) ≤ 3*(r:ℝ)^2*(ratio r-1) := by
    have ha' := mul_le_mul_of_nonneg_right (alpha_lt r).le
      (show 0 ≤ 3*(r:ℝ)-5 by linarith [d.r3])
    have hc' := mul_le_mul_of_nonneg_left d.cp.le (show 0 ≤ 3*(r:ℝ)^2 by positivity)
    nlinarith [d.r3]
  linarith only [mul_le_mul_of_nonneg_left hx d.ap.le,d.at_price,
    mul_le_mul_of_nonneg_right ha d.pos.le,d.slack]

/-- An unfinished block loses at least one reused y. The offset e
counts this loss and compensates for every missing block. -/
theorem offset (i e : ℝ) :
    i+2-ratio r-(ratio r-1)*((i*r-e)*d.τ) =
      (i-r+((r:ℝ)+1)*e)/den r := by
  have h : (ratio r-1)*d.τ = ((r:ℝ)+1)/den r := by
    have he : ratio r-1 = ((r:ℝ)+1)^2 / den r := by
      change 2 + (r:ℝ)/den r - 1 = _
      have hp := den_pos r
      field_simp
      unfold den
      ring
    rw [he,div_mul_eq_mul_div,pow_two,mul_assoc,d.unit,mul_one]
  rw [mul_left_comm (ratio r-1),h]
  change i+2-(2+(r:ℝ)/den r)-_ = _
  have hp := den_pos r
  field_simp
  unfold den
  ring

end OBP.Param.Scale

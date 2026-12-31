import DD.Budget.Dawn
import DD.Curvature
import DD.Correlation
import DD.Triad
/-! Cross-period comparison at an arbitrary pair of labels. A common
chord quotient controls both sides of the switching point. -/
namespace DD.Budget
open Price Clock
noncomputable section

theorem q_strict {t : ℝ} (ht : 0 < t) : 0 < q t := by
  rw [q,sub_pos,p,decay,Real.exp_lt_one_iff,one_mul]
  exact neg_neg_of_pos ht

theorem chord_decay {σ : ℝ} (a : 0 ≤ σ) (b : σ ≤ 1) (t : ℝ) :
    decay σ t ≤ 1-σ+σ*p t := by
  simpa [p] using chord a b t

def ratio (σ t : ℝ) := (decay (1-σ) t-p t) / q t
def coin (σ t : ℝ) := decay (2-σ) t - p t ^ 2

theorem ratio_nn {σ t : ℝ} (a : 0 ≤ σ) (ht : 0 < t) : 0 ≤ ratio σ t :=
  div_nonneg (sub_nonneg.mpr (decreases (sub_le_self _ a) ht.le)) (q_strict ht).le

theorem ratio_dx (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ratio σ)
      ((decay (1-σ) t * (decay σ t-(1-σ+σ*p t)))/(q t)^2) t := by
  have qa : HasDerivAt q (p t) t := by
    have h := (decay_deriv 1 t).const_sub 1
    simp only [mul_neg_one,neg_neg] at h;exact h
  have p1 : HasDerivAt p (-(p t)) t := by
    have h := decay_deriv 1 t
    rw [mul_neg_one] at h;exact h
  have h := ((decay_deriv (1-σ) t).sub p1).div qa (q_strict ht).ne'
  have e : (decay (1-σ) t * (-(1-σ)) - -(p t)) * q t -
      (decay (1-σ) t-p t)*p t = decay (1-σ) t * (decay σ t-(1-σ+σ*p t)) := by
    have f : decay (1-σ) t * decay σ t = p t := by rw [←decay_add,sub_add_cancel];rfl
    rw [mul_sub (decay (1-σ) t) (decay σ t) _,f,q];ring
  rw [←e]
  exact h

theorem ratio_down {σ : ℝ} (a : 0 ≤ σ) (b : σ ≤ 1) : AntitoneOn (ratio σ) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _) ?_ ?_ ?_
  · exact fun t ht => (ratio_dx σ ht).continuousAt.continuousWithinAt
  · exact fun t ht => (ratio_dx σ (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(ratio_dx σ (interior_subset ht)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (decay_pos ..).le
        (sub_nonpos.mpr (chord_decay a b _))) (sq_nonneg _)

theorem coin_eq (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    coin σ t = p t*q t*ratio σ t := by
  rw [coin,ratio,mul_assoc, mul_div_cancel₀ _ (q_strict ht).ne',
      show 2-σ = 1+(1-σ) by ring,decay_add]
  rw [show decay 1 t = p t from rfl];ring

theorem coin_high {σ t : ℝ} (lo : 0 ≤ σ) (hi : σ ≤ 1) (ht : 0 ≤ t) :
    0 ≤ coin σ t ∧ coin σ t ≤ p t*q t := by
  rw [coin,q]
  have e : p t^2 = decay 2 t := by rw [p,pow_two,←decay_add];norm_num
  have f : decay (2-σ) t ≤ p t := decreases (by linarith) ht
  exact ⟨sub_nonneg.mpr (e.trans_le (decreases (by linarith) ht)),by linarith⟩

theorem coin_early {σ t : ℝ} (lo : 0 ≤ σ) (hi : σ ≤ 1) (ht : dawn t) :
    ratio σ Price.cut * (p t*q t) ≤ coin σ t := by
  rw [coin_eq _ ht.1,mul_comm]
  exact mul_le_mul_of_nonneg_left (ratio_down lo hi ht.1 cut_pos ht.2.le)
    (mul_nonneg (p_pos _).le (q_pos ht.1.le))

theorem coin_late {σ t : ℝ} (lo : 0 ≤ σ) (hi : σ ≤ 1) (ht : dusk t) :
    coin σ t ≤ ratio σ Price.cut * (p t*q t) := by
  rw [coin_eq _ (cut_pos.trans ht),mul_comm (ratio ..)]
  exact mul_le_mul_of_nonneg_left (ratio_down lo hi cut_pos (cut_pos.trans ht) ht.le)
    (mul_nonneg (p_pos _).le (q_pos (cut_pos.trans ht).le))

end
end DD.Budget

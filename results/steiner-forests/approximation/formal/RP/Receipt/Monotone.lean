import RP.Receipt.Mixed
import RP.Relay.Interpolate
namespace Rates
open Relay (Unit mix mixMono mixLeft mixRight mixSelf mixMin mixMax mixExist)

variable {a b c d s t D D' : ℚ}

theorem umono (h : a ≤ b) : u a ≤ u b :=
  min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (by norm_num)))

theorem omono (h : a ≤ b) : offer a ≤ offer b :=
  min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (by norm_num)))

theorem ononneg (a : ℚ) : 0 ≤ offer a := le_min ppos.le (le_max_left ..)
theorem unonneg (a : ℚ) : 0 ≤ u a := le_min ppos.le (le_max_left ..)
theorem below (hs : 0 ≤ s) : u s ≤ s := by
  unfold u
  by_cases h₁ : s ≤ 634/1000
  · exact (min_le_right ..).trans (max_le hs (by linarith only [h₁,hs]))
  exact (min_le_left ..).trans (by unfold p; linarith only [h₁])

theorem low_mono (ha : a ≤ s) (hb : s ≤ b) :
    scaleFloor a b ≤ scaleFloor s s := by
  unfold scaleFloor
  gcongr

theorem equal_floor (s : ℚ) : scaleFloor s s = s-u s := by
  unfold scaleFloor u cutoff
  by_cases h₁ : s ≤ 634/1000
  · rw [max_eq_left (show (s-634/1000)/(417/1000) ≤ 0 from by linarith),
        min_eq_right ppos.le, sub_zero]
    rw [min_eq_left (le_max_of_le_right (by linarith))]
    exact max_eq_right (by linarith only [ppos])
  by_cases h₂ : s ≤ 634/1000+(417/1000)*p
  · rw [max_eq_right (show (0:ℚ) ≤ (s-634/1000)/(417/1000) by linarith),
        min_eq_right (show (s-634/1000)/(417/1000) ≤ p by linarith)]
    rw [max_eq_right (show 634/1000+(417/1000)*p-p ≤ (634/1000-583/1000*s)/(417/1000)
          by linarith),
      min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  rw [min_eq_left (le_max_of_le_right (show p ≤ (s-634/1000)/(417/1000) by linarith))]
  exact max_eq_left (min_le_of_right_le (max_le (by linarith) (by linarith)))

theorem Pmono (h' : D ≤ D') : P D ≤ P D' :=
  mul_le_mul_of_nonneg_left h' (mul_nonneg (by norm_num) hpos.le)
theorem Rmono (h' : D ≤ D') : R D ≤ R D' :=
  mul_le_mul_of_nonneg_left h' (mul_nonneg (by norm_num) γpos.le)
theorem charge_mono (t : Plan) (h' : D ≤ D') : t.charge D ≤ t.charge D' :=
  mul_le_mul_of_nonneg_left h'
    (add_nonneg (mul_nonneg (by norm_num) (apos _)) (bpos _))
theorem largest_mono {f g : Plan → ℚ} (h : ∀ t,f t ≤ g t) : largest f ≤ largest g :=
  max_le_max (h _) (max_le_max (h _) (h _))
theorem Mmono (h' : D ≤ D') : M D ≤ M D' :=
  max_le_max (max_le_max (Pmono h') (Rmono h'))
    (largest_mono fun t => add_le_add le_rfl (charge_mono t h'))
theorem Umono (h' : D ≤ D') : U D ≤ U D' :=
  max_le_max (max_le_max (Pmono h') (Rmono h'))
    (largest_mono fun t => add_le_add le_rfl (charge_mono t h'))
theorem hierarchy (D : ℚ) : P D ≤ U D ∧ R D ≤ U D ∧ U D ≤ M D :=
  ⟨le_max_of_le_left (le_max_left ..),le_max_of_le_left (le_max_right ..),
    max_le_max le_rfl (largest_mono fun t =>
      add_le_add (show 2*t.c/3 ≤ t.c by linarith only [cpos t]) le_rfl)⟩
theorem gincome (ha : a ≤ s) (x : ℚ) : gain a x ≤ gain s x :=
  mul_le_mul_of_nonneg_left ha (le_max_left ..)
end Rates

import DD.Tile.Value
namespace DD.Tile
open Finset Kind
noncomputable section

theorem score_mono {j : ℕ} {w : ℕ → ℝ} (nn : ∀ i, 0 ≤ w i)
    {f g : Node → ℚ} (le : ∀ i, f i ≤ g i) : score j w f ≤ score j w g := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast le (node (mesh j) i)) (nn i)

namespace Job.Label
def Legal (l : Label) := 0 < l.ratio ∧ 0 ≤ l.gain

theorem well (a : Job) (rgt : Bool) : (a.badge rgt).Legal := by
  unfold badge Legal
  dsimp only
  split
  · dsimp only
    split_ifs <;> norm_num
  · dsimp only
    split_ifs <;> norm_num

theorem fee_mul (l : Label) : ((cE2*l.gain:ℚ):ℝ) = Price.E₂*l.gain := by
  rw [Rat.cast_mul,show (cE2:ℝ) = Price.E₂ from change_units.2.2.2.2.2.2.1]

theorem data_floor {l : Label} {t r d : ℝ} {j : ℕ} {w : ℕ → ℝ}
    (k : l.Legal) (nn : 0 ≤ r) (h : Weights j t r 0 w) :
    score j w (fun n => min (meshPrice l.off n) (meshPrice l.onState n)) -
       ((cE2*l.gain:ℚ):ℝ) * max 0 d ≤ l.net t r d ∧
    score j w (fun n => min (meshPrice l.off n)
      (meshPrice l.onState n - cE2*l.gain*n.1/l.ratio)) ≤ l.net t r d := by
  have left := h.price l.off
  have right := h.price l.onState
  have lowt := (Lanes.rise h).scale (cE2*l.gain/l.ratio)
  have rise : Lanes j w (fun n => cE2*l.gain*n.1/l.ratio)
      (((cE2*l.gain/l.ratio:ℚ):ℝ)*r) := by
    simpa only [div_mul_eq_mul_div] using lowt
  have pos : (0:ℝ) < l.ratio := by exact_mod_cast k.1
  have nz : 0 ≤ (l.gain:ℝ) := by exact_mod_cast k.2
  have pq := mul_nonneg (Price.early.1.trans Price.early.2.1).le nz
  rw [net,l.fee_mul]
  split
  · rename_i m
    refine ⟨sub_le_sub ((score_mono h.nn (fun _ => min_le_right _ _)).trans_eq right) le_rfl, (score_mono h.nn (fun i => min_le_right _ _)).trans ?_⟩
    have e := right.sub rise
    unfold Lanes at e
    rw [e,Rat.cast_div,Rat.cast_natCast,l.fee_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (max_le (div_nonneg nn pos.le) ((le_div_iff₀ pos).mpr (by rwa [mul_comm]))) pq)
  · refine ⟨(sub_le_self _ (mul_nonneg pq (le_max_left ..))).trans ?_,?_⟩
    · exact (score_mono h.nn fun i => min_le_left _ _).trans_eq left
    · exact (score_mono h.nn fun i => min_le_left _ _).trans_eq left

end Job.Label
end
end DD.Tile

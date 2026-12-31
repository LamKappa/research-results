import DD.Late.Assign
/-! Global high/low projection of the two unconditional wet exchanges. -/
namespace DD.Late
open Price
noncomputable section

def ccr (m d : ℝ) := full4 - 2*s*d - I m
def cyr (m d : ℝ) := 2*δ-δ₃-s*d-I m

theorem flat_le {m : ℝ} (low : I m ≤ δ) :
    I m ≤ θ m * δ + (1-θ m)*δ₃ := by
  have e := clipped m
  rw [min_eq_left low] at e
  exact e.ge.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_right ..) (sub_nonneg.mpr (θ_bounds m).2)))

theorem raw_bound {m d : ℝ} (mp : 0 < m) (x : 0 ≤ d) :
    ccr m d ≤ reserve ∧ cyr m d ≤ reserve := by
  have e : full4 ≤ reserve ∧ 2*δ-δ₃ ≤ reserve := by
    norm_num [full4,δ,δ₃,reserve,h,s]
  rw [ccr,cyr]
  constructor <;> linarith [mass_nonneg mp,mul_nonneg s_bounds.1.le x]

theorem cc_fees {m d : ℝ} (lo : 2*Δ m ≤ d) :
    θ m*(29/1000)+(1-θ m)*(50/1000) ≤ max 0 (ccr m d) + 2/3*d := by
  have bounds := cross_lower
  have d0 : 0 ≤ d := by linarith [Δ_pos m]
  rcases le_total (I m) δ with left|right
  · have a := flat_le left
    have t := mul_le_mul_of_nonneg_left bounds.1 (sub_nonneg.mpr (θ_bounds m).2)
    have n : 29/1000 ≤ full4 - δ := by norm_num [full4,s,δ,δ₃]
    have b := mul_le_mul_of_nonneg_left n (θ_bounds m).1
    have c := mul_le_mul_of_nonneg_right bounds.2.2.1 d0
    refine le_trans ?_ (add_le_add (le_max_right ..) le_rfl)
    rw [ccr];linarith only [a,t,b,c]
  · rw [θ_full right]
    rw [Δ,max_eq_right (sub_nonneg.mpr right)] at lo
    have q : 78/100*ccr m d ≤ max 0 (ccr m d) :=
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num : (0:ℝ) ≤ 78/100)).trans
        (mul_le_of_le_one_left (le_max_left ..) (by norm_num))
    have e := mul_le_mul_of_nonneg_right bounds.2.2.2.1 d0
    unfold ccr at *
    linarith only [lo,q,e,bounds.2.1]

theorem cy_fees {m d : ℝ} (lo : Δ m ≤ d) :
    θ m*(54/100*e)+(1-θ m)*(2*e) ≤ max 0 (cyr m d) + 2/3*d := by
  have bounds := cross_lower
  have d0 := (Δ_pos m).trans lo
  have rate : e = δ-δ₃ := rfl
  rcases le_total (I m) δ with left|right
  · have a := flat_le left
    have p : s ≤ 2/3 := by norm_num [s]
    have t := mul_le_mul_of_nonneg_right p d0
    have k : 54/100*e ≤ e := by linarith [e_pos]
    have r := mul_le_mul_of_nonneg_left k (θ_bounds m).1
    refine le_trans ?_ (add_le_add (le_max_right ..) le_rfl)
    rw [cyr]
    unfold e at r ⊢
    linarith only [a,t,r]
  · rw [θ_full right]
    rw [Δ,max_eq_right (sub_nonneg.mpr right)] at lo
    have q : 54/100*cyr m d ≤ max 0 (cyr m d) :=
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num : (0:ℝ) ≤ 54/100)).trans
        (mul_le_of_le_one_left (le_max_left ..) (by norm_num))
    have r := mul_le_mul_of_nonneg_right bounds.2.2.2.2.1 d0
    unfold cyr at *
    linarith only [lo,q,r,rate]

end
end DD.Late

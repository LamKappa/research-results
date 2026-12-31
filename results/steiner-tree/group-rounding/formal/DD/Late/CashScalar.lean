import DD.Late.Assign
/-! The two possible clipping thresholds for a direct leaf with a
two-leaf sibling. Width r earns the high-layer premium, the remainder
retains only the two ordinary contacts and usable covariance. -/
namespace DD.Late
open Price
noncomputable section

theorem at_most_three {m : ℝ} (l : 0 < m) (u : m ≤ 3) :
    max 0 (δ-I m) = (1-θ m)*e := by
  have d3 := I_three.ge.trans (I_decreasing l u)
  rcases le_total (I m) δ with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),sub_mul,one_mul]
    have v : θ m*e = I m-δ₃ := interpolate d3 h
    linarith [show e = δ-δ₃ from rfl]
  · rw [max_eq_left (sub_nonpos.mpr h),θ_full h,sub_self,zero_mul]

theorem cherry_scalar {m n J B Y P : ℝ} (mp : 0 < m) (mu : m ≤ 3) (pc : 0 < n)
    (mn : n ≤ m) (joint : 2*max 0 (δ-I m)+J ≤ P)
    (cov : B ≤ J+Δ m) (bound : Y ≤ B/3) (room : Y ≤ both)
    (payment : 19/1000*θ m ≤ 2/3*(J+Δ n))
    (jn : 0 ≤ J) :
    let want := 2*max 0 (δ-I m)+max 0 (Y-Δ m/3)
    want ≤ min (allocation m) P ∧
      want + 19/1000*θ m ≤ min (allocation m) P + 2/3*Δ n := by
  intro want
  let W := max 0 (δ-I m)
  let E := max 0 (Y-Δ m/3)
  have p : E ≤ J/3 := max_le (by linarith) (by linarith)
  change 2*W+J ≤ P at joint
  have d := Δ_mono pc mn
  have e : 0 ≤ Δ n := Δ_pos _
  have q := Δ_pos m
  have x : want ≤ P := by change 2*W+E ≤ P;linarith
  have y : want + 19/1000*θ m ≤ P+2/3*Δ n := by
    change 2*W+E + _ ≤ _
    linarith
  have first : reserve-I m ≤ allocation m := (le_max_left ..).trans (le_max_right ..)
  have second : both-Δ m/3 ≤ allocation m := (le_max_right ..).trans (le_max_right ..)
  have r0 := reserve_lower.1
  have cap : 0 ≤ both := reserve_upper.2.2.1
  have under : E ≤ both := max_le cap (by linarith)
  have key : want ≤ allocation m ∧
      want + 19/1000*θ m ≤ allocation m+2/3*Δ n := by
    change 2*W+E ≤ _ ∧ 2*W+E+_ ≤ _
    rcases le_total (I m) δ with r|r
    · have p : W = δ-I m := max_eq_right (sub_nonneg.mpr r)
      have u : W = (1-θ m)*Price.e := at_most_three mp mu
      have rem := mul_le_mul_of_nonneg_left reserve_lower.2.2.2.le (sub_nonneg.mpr (θ_bounds m).2)
      have θ0 := (θ_bounds m).1
      unfold ξ at r0 rem
      constructor <;> linarith only [p,u,under,rem,first,r0,θ0,e]
    · have a : W = 0 := max_eq_left (sub_nonpos.mpr r)
      have k : Δ m = I m - δ := max_eq_right (sub_nonneg.mpr r)
      have b0 : 19/1000 ≤ both := by norm_num [both,s]
      have b1 : E ≤ allocation m :=
        max_le (le_max_left ..) ((sub_le_sub_right room _).trans second)
      rw [a,θ_full r]
      refine ⟨by linarith only [b1],?_⟩
      unfold ξ at r0
      rcases (show E = 0 ∨ E = Y-Δ m/3 from max_choice _ _) with h|h <;>
        linarith only [d,k,b0,h,first,second,room,r0,q]
  refine ⟨le_min key.1 x,?_⟩
  rcases min_choice (allocation m) P with h|h
  · rw [h];exact key.2
  · rw [h];exact y
end
end DD.Late

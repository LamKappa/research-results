import DD.Enclosures

namespace DD.Price
open Clock
noncomputable section

theorem squares : cut ^ 2 ≤ (176027/100000:ℝ)^2 :=
  pow_le_pow_left₀ cut_pos.le cut_upper.le 2

theorem G2 : 2165/10000 < G 2 ∧ G 2 < 2166/10000 := by
  unfold G F;rw [d2x1];unfold s
  constructor <;> linarith only [cut_lower,cut_upper]

theorem G3 : 1075/10000 < G 3 ∧ G 3 < 1076/10000 := by
  unfold G F;rw [d3x1];unfold s
  constructor <;> linarith only [cut_lower,cut_upper]

theorem J2 : 1704/10000 < J 2 := by
  unfold J G F;rw [d2x1];unfold s
  linarith only [cut_upper,squares]

theorem J3 : 664/10000 < J 3 := by
  unfold J G F;rw [d3x1];unfold s
  linarith only [cut_upper,squares]

theorem J4 : 3/100 < J 4 := by
  unfold J G F;rw [d4x1];unfold s
  linarith only [cut_upper,squares]

theorem F1to2 : F 1 - F 2 < 343/1000 := by norm_num [F,d1x1,d2x1,s]
theorem F2to3 : F 2 - F 3 < 15358/100000 := by norm_num [F,d2x1,d3x1,s]
theorem F3to4 : F 3 - F 4 < 8186/100000 := by norm_num [F,d3x1,d4x1,s]

theorem Fsmall0 : F (8/5) - F 2 < 4/10 * (257/1000) := by
  unfold F;rw [d2x1];unfold s;linarith only [d8x5.1]

theorem Fsmall1 : F (13/5) - F 3 < 4/10 * (123/1000) := by
  unfold F;rw [d3x1];unfold s;linarith only [d13x5.1]

theorem mass69 : I (69/50) < Imax := by
  unfold I Imax;linarith only [d69x50.2]

theorem mass175 : I (7/4) - δ < 46/1000 * (2-7/4) := by
  unfold I δ s;linarith only [d7x4.2]
theorem mass165 : I (33/20) - δ < 53/1000 * (2-33/20) := by
  unfold I δ s;linarith only [d33x20.2]

theorem mass25 : I (5/2) ≤ δ₃+e/4 := by
  unfold I e δ δ₃ s;linarith only [d5x2.2]

theorem double_discount : (19/1000:ℝ) < 2/3*δ*(cut+1/2) := by
  unfold δ s; linarith only [cut_lower]

theorem weak_four : 36/1000 + 4/3*(I (7/4)-δ) < (524/10000:ℝ) := by
  unfold I δ s;linarith only [d7x4.2]

theorem weak_ge25 : 36/1000 < 1/4 * (G 2 - 4/3 * (53/1000)) := by
  linarith only [G2.1]

theorem weak_ge35 : 36/1000 < 35/100 * (G 2 - 4/3 * (8/100)) := by
  linarith only [G2.1]

theorem pair_floor0 : 63/1000 < G 2 - 2*G 3 + G 4 := by
  unfold G F;rw [d2x1,d3x1,d4x1];unfold s
  linarith only [cut_lower,cut_upper]
theorem pair_floor1 : 23/1000 < G 3 - 2*G 4 + G 5 := by
  unfold G F;rw [d3x1,d4x1,d5x1];unfold s
  linarith only [cut_lower,cut_upper]

theorem window_floor1 : 4/100 < G 2 - 3*G 3 + 3*G 4 - G 5 := by
  unfold G F;rw [d2x1,d3x1,d4x1,d5x1];unfold s
  linarith only [cut_lower,cut_upper]

theorem window_floor2 : 134/10000 < G 3 - 3*G 4 + 3*G 5 - G 6 := by
  unfold G F;rw [d3x1,d4x1,d5x1,d6x1];unfold s
  linarith only [cut_lower,cut_upper]

@[simp] theorem I_one : I 1 = s := by norm_num [I,d1x1]
@[simp] theorem I_two : I 2 = δ := by rw [I,d2x1,δ]
@[simp] theorem I_three : I 3 = δ₃ := by rw [I,d3x1,δ₃]

end
end DD.Price

import DD.Scalars
import DD.Curvature
namespace DD.Price
noncomputable section
open Clock

def Δ (m : ℝ) := max 0 (I m-δ)
def θ (m : ℝ) := min 1 (max 0 (I m - δ₃) / e)
def massLow (m : ℝ) := min (I m) δ₃
def allocation (m : ℝ) := max 0 (max (reserve-I m) (both-Δ m/3))

theorem e_pos : 0 < e := by norm_num [e,δ,δ₃,s]
theorem e₃_pos : 0 < e₃ := by norm_num [e₃,e,δ,δ₃,s]
theorem δ_pos : 0 < δ := by norm_num [δ,s]
theorem δ_ge : δ₃ ≤ δ := sub_nonneg.mp e_pos.le
theorem θ_bounds (m : ℝ) : 0 ≤ θ m ∧ θ m ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_left ..) e_pos.le),min_le_left ..⟩
theorem mass_nonneg {a : ℝ} (h : 0 < a) : 0 ≤ I a :=
  div_nonneg (decay_pos ..).le h.le
theorem Δ_pos (m : ℝ) : 0 ≤ Δ m := le_max_left ..

variable {a b m : ℝ}

theorem θ_mono (ha : 0 < a) (h : a ≤ b) : θ b ≤ θ a :=
  min_le_min le_rfl (div_le_div_of_nonneg_right (max_le_max le_rfl
    (sub_le_sub_right (I_decreasing ha h) δ₃)) e_pos.le)

theorem Δ_mono (ha : 0 < a) (h : a ≤ b) : Δ b ≤ Δ a :=
  max_le_max le_rfl (sub_le_sub_right (I_decreasing ha h) δ)

theorem low_mono (ha : 0 < a) (h : a ≤ b) : massLow b ≤ massLow a :=
  min_le_min (I_decreasing ha h) le_rfl

theorem θ_full (h : δ ≤ I m) : θ m = 1 := by
  rw [θ,min_eq_left]
  rw [le_div_iff₀ e_pos,one_mul]
  exact le_max_of_le_right (sub_le_sub_right h δ₃)

theorem θ_cherry (hm : 0 < m) (h : m ≤ 2) : θ m = 1 :=
  θ_full (I_two ▸ I_decreasing hm h)

theorem θ_empty (h : 3 ≤ m) : θ m = 0 := by
  have e0 : I m ≤ δ₃ := (I_decreasing (by norm_num) h).trans I_three.le
  rw [θ,max_eq_left (sub_nonpos.mpr e0),zero_div,min_eq_right zero_le_one]

theorem Δ_empty (h : 2 ≤ m) : Δ m = 0 := by
  have e0 : I m ≤ δ := (I_decreasing (by norm_num) h).trans I_two.le
  rw [Δ,max_eq_left (sub_nonpos.mpr e0)]

theorem max_mass (h : 69/50 ≤ m) : I m ≤ Imax :=
  (I_decreasing (by norm_num) h).trans mass69.le

theorem interpolate {z : ℝ} (hz : δ₃ ≤ z) (h : z ≤ δ) :
    min 1 (max 0 (z-δ₃)/e) * e = z - δ₃ := by
  rw [max_eq_right (sub_nonneg.mpr hz),min_eq_right,div_mul_cancel₀ _ e_pos.ne']
  rw [div_le_iff₀ e_pos,one_mul]
  exact sub_le_sub_right h _

theorem clipped (a : ℝ) :
    θ a * δ + (1-θ a)*massLow a = min (I a) δ := by
  rcases le_total δ (I a) with h|h
  · rw [min_eq_right h,θ_full h]; ring
  rw [min_eq_left h,massLow]
  rcases le_total δ₃ (I a) with z|z
  · rw [min_eq_right z]
    have hm : θ a * (δ-δ₃) = I a-δ₃ := interpolate z h
    linarith
  · have ht : θ a = 0 := by
      rw [θ,max_eq_left (sub_nonpos.mpr z),zero_div,min_eq_right zero_le_one]
    rw [min_eq_left z,ht];ring

theorem repr_mass (m : ℝ) :
    I m = θ m*δ + (1-θ m)*massLow m + Δ m := by
  rw [clipped,Δ]
  rcases le_total δ (I m) with h|h
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)];ring
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]

theorem chord_bound {u k : ℝ} (lo : 0 < u) (hu : u < 2)
    (base : I u - δ ≤ k*(2-u)) (h : u ≤ m) (r : m ≤ 2) (hk : 0 ≤ k) :
    Δ m ≤ k*(2-m) := by
  have z := I_chord lo h r
  rw [I_two] at z
  apply max_le (mul_nonneg hk (sub_nonneg.mpr r))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  linarith only [z,mul_le_mul_of_nonneg_left base (sub_nonneg.mpr r)]

theorem Δ_bound (h : 69/50 ≤ m) : Δ m ≤ 8/100 * max 0 (2-m) := by
  rcases le_total 2 m with r|r
  · rw [Δ_empty r,max_eq_left (sub_nonpos.mpr r),mul_zero]
  rw [max_eq_right (sub_nonneg.mpr r)]
  refine chord_bound (by norm_num) (by norm_num) ?_ h r (by norm_num)
  have g := mass69
  unfold Imax at g
  unfold δ s; linarith only [g]

theorem θ_chord {y : ℝ} (hy : 0 ≤ y) (he : I m - δ₃ ≤ y*e) : θ m ≤ y := by
  apply (min_le_right ..).trans
  rw [div_le_iff₀ e_pos]
  exact max_le (mul_nonneg hy e_pos.le) he

theorem θ_back (l : 5/2 ≤ m) (r : m ≤ 3) : θ m ≤ (3-m)/2 := by
  have z := I_chord (by norm_num) l r
  rw [I_three] at z
  apply θ_chord (by linarith)
  linarith only [z,mul_le_mul_of_nonneg_left mass25 (sub_nonneg.mpr r)]

theorem θ_front (l : 2 ≤ m) (r : m ≤ 5/2) : θ m ≤ (3-m)*3/2 - 1/2 := by
  have z := I_chord (by norm_num) l r
  rw [I_two] at z
  apply θ_chord (by linarith)
  have w := mul_le_mul_of_nonneg_left mass25 (sub_nonneg.mpr l)
  unfold e at w ⊢
  linarith only [w,z]

end
end DD.Price

import BOne.MedianVertex

/-! The diameter certificate for the isosceles format. Eliminating the
two Cauchy inequalities leaves squares. Neither an ordering of the
radii nor nondegeneracy of the observed triangle is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 8192
namespace BOne.Median
open Acute

def edge (a b c r s : ℝ) :=
  Real.sqrt (r^2+s^2 + ((a^2+b^2-c^2)/(a*b))*(r*s))

def half (a b r s t : ℝ) := (edge a b b r s+edge a b b r t+edge b b a s t)/2

variable {a b c r s t d : ℝ}

theorem edge_bound (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hd : 0 ≤ d)
    (h : a^2+b^2+a*b*(r^2+s^2-d^2)/(r*s) ≤ c^2) :
    edge a b c r s ≤ d := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hd,?_⟩
  rw [div_mul_eq_mul_div,←le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < a*b)]
  rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < r*s)] at h
  linarith only [h]

theorem diameter_pos (hb : 0 < b) (hac : a^2 < 2*b^2) : 0 < diameter a b := by
  have he : 0 < 4*b^2-a^2 := by linarith [sq_pos_of_pos hb]
  unfold diameter
  positivity

private theorem certificate {e v : ℝ} (hb : 0 < b) (hac : a^2 < 2*b^2)
    (h : (4*b^2-a^2)*v^2 ≤ 4*b^4*e) : v ≤ diameter a b * Real.sqrt e := by
  have he : 0 < 4*b^2-a^2 := by linarith [sq_pos_of_pos hb]
  rw [diameter,div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr he)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt he.le,mul_pow]
  have hs : e ≤ (Real.sqrt e)^2 := by
    rcases le_total 0 e with hz|hz
    · exact (Real.sq_sqrt hz).symm.le
    exact hz.trans (sq_nonneg _)
  linarith only [h,mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 4*b^4 by positivity)]

theorem long_short (ha : 0 < a) (hb : 0 < b) (hac : a^2 < 2*b^2) (r s : ℝ) :
    a*r+b*s ≤ diameter a b * edge a b b r s := by
  apply certificate hb hac
  rw [show (a^2+b^2-b^2)/(a*b) = a/b by field_simp;ring]
  have he : 4*b^4*(r^2+s^2+a/b*(r*s)) - (4*b^2-a^2)*(a*r+b*s)^2 =
      ((2*b^2-a^2)*r-a*b*s)^2 := by field_simp;ring
  exact sub_nonneg.mp (he.symm ▸ sq_nonneg _)

theorem short_short (hb : 0 < b) (hac : a^2 < 2*b^2) (s t : ℝ) :
    b*s+b*t ≤ diameter a b * edge b b a s t := by
  apply certificate hb hac
  have he : 4*b^4*(s^2+t^2+(b^2+b^2-a^2)/(b*b)*(s*t)) -
      (4*b^2-a^2)*(b*s+b*t)^2 = (a*b*(s-t))^2 := by field_simp;ring
  exact sub_nonneg.mp (he.symm ▸ sq_nonneg _)

theorem side_bounds (ha : 0 < a) (hb : 0 < b) (hac : a^2 < 2*b^2) :
    a ≤ diameter a b ∧ b ≤ diameter a b := by
  constructor
  · simpa [edge] using long_short ha hb hac 1 0
  · simpa [edge] using long_short ha hb hac 0 1

theorem disk (ha : 0 < a) (hb : 0 < b) (hac : a^2 < 2*b^2) (r s t : ℝ) :
    a*r+b*s+b*t ≤ diameter a b * half a b r s t := by
  unfold half
  linear_combination (1/2:ℝ)*long_short ha hb hac r s +
    (1/2:ℝ)*long_short ha hb hac r t + (1/2:ℝ)*short_short hb hac s t

end BOne.Median

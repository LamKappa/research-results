import BOne.GainArc

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! Ordinary radial geometry. Use the cosine of the supplementary
angle. An overlap is rationalized before taking any variations. -/
def chord (a x y : ℝ) := √(x^2+y^2+2*a*x*y)
def span (a x y : ℝ) := x+y+chord a x y
def overlap (a x y : ℝ) := (1-a)/span a x y
def obstacle (a b σ ρ x y : ℝ) :=
  2*overlap a x y - σ*overlap b x y + ρ*(x⁻¹+y⁻¹)

variable {a b x y σ ρ : ℝ}

theorem chord_cont : Continuous (fun p : ℝ × ℝ × ℝ => chord p.1 p.2.1 p.2.2) := by
  unfold chord
  fun_prop

theorem flip (a x y : ℝ) : chord a x y = chord a y x := by
  unfold chord
  congr 1
  ring

theorem chord_sq (ha : -1 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    chord a x y ^ 2 = x^2+y^2+2*a*x*y := by
  apply Real.sq_sqrt
  linarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_right ha (mul_nonneg hx hy)]

theorem chord_positive (ha : -1 < a) (hx : 0 < x) (hy : 0 < y) : 0 < chord a x y := by
  apply Real.sqrt_pos.mpr
  linarith only [sq_nonneg (x-y),mul_lt_mul_of_pos_right ha (mul_pos hx hy)]

theorem chord_max (ha : a ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    chord a x y ≤ x+y := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hx hy)]⟩

theorem chord_order (h : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    chord a x y ≤ chord b x y := by
  apply Real.sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)]

theorem scale (a x y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    chord a (r*x) (r*y) = r*chord a x y := by
  unfold chord
  rw [show (r*x)^2+(r*y)^2+2*a*(r*x)*(r*y) = r^2*(x^2+y^2+2*a*x*y) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem span_pos (a : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < span a x y :=
  add_pos_of_pos_of_nonneg (add_pos hx hy) (Real.sqrt_nonneg _)

theorem overlap_eq (ha : -1 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    2 * overlap a x y = x⁻¹+y⁻¹ - chord a x⁻¹ y⁻¹ := by
  have eq : chord a x⁻¹ y⁻¹ = (x*y)⁻¹ * chord a x y := by
    rw [flip a x y,←scale _ _ _ (by positivity : 0 ≤ (x*y)⁻¹),
      show (x*y)⁻¹*y=x⁻¹ by field_simp,show (x*y)⁻¹*x=y⁻¹ by field_simp]
  rw [eq,overlap]
  have h := span_pos a hx hy
  field_simp
  unfold span
  linarith only [chord_sq ha hx.le hy.le]

theorem obstacle_pos (hx : 0 < x) (hy : 0 < y) (ha : a < 1)
    (hab : a ≤ b) (hb : b ≤ 1) (hs : σ ≤ 1) (hp : 0 ≤ ρ) :
    0 < obstacle a b σ ρ x y := by
  have h0 := span_pos a hx hy
  have h1 : 0 < overlap a x y := div_pos (sub_pos.mpr ha) h0
  have h2 : 0 ≤ overlap b x y := div_nonneg (sub_nonneg.mpr hb) (span_pos b hx hy).le
  have h3 : overlap b x y ≤ overlap a x y :=
    (div_le_div_of_nonneg_right (sub_le_sub_left hab 1) (span_pos b hx hy).le).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr ha.le) h0
        (add_le_add le_rfl (chord_order hab hx.le hy.le)))
  unfold obstacle
  linarith only [h1,h3,mul_le_of_le_one_left h2 hs,mul_nonneg hp
    (show 0 ≤ x⁻¹+y⁻¹ by positivity)]

theorem obstacle_scale (a b σ ρ x y : ℝ) {r : ℝ} (hr : 0 < r) :
    obstacle a b σ ρ (r*x) (r*y) = (obstacle a b σ ρ x y)/r := by
  have eq (a) : span a (r*x) (r*y) = r*span a x y := by
    rw [span,span,scale _ _ _ hr.le];ring
  unfold obstacle overlap
  rw [eq,eq,mul_inv_rev,mul_inv_rev]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end BOne.Circle

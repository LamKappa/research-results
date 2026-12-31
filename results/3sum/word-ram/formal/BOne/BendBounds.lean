import BOne.BendLine

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! A common majorant, locally bounded for p positive, independent
of both the angular variable and the reciprocal dimension. -/
variable {d p q k t T U a b x y ε : ℝ}

def ceiling (p q k : ℝ) :=
  1+4/p^2*(|q|+|k| * |p|)+132/p^2*(1+k^2)

theorem ceil_one (p q k : ℝ) : 1 ≤ ceiling p q k := by
  unfold ceiling
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem unit_sq (h : t ∈ Ioc (0:ℝ) 1) : t^2 ≤ 1 :=
  (pow_le_pow_left₀ h.1.le h.2 2).trans_eq (one_pow _)

theorem term_bound (d p q t : ℝ) : ‖term d p q t‖ ≤ 1 := by
  rw [Real.norm_eq_abs,term,abs_div,abs_neg,abs_of_pos (kernel_bounds ..).1,
    abs_of_pos (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact (kernel_bounds ..).2.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem first_bound (hp : 0 < p) (ht : t ∈ Ioc (0:ℝ) 1) (d q k : ℝ) :
    ‖first d p q k t‖ ≤ ceiling p q k := by
  rw [first,norm_mul,Real.norm_of_nonneg (Znn ..),Real.norm_eq_abs]
  have h : |drift p q k t| ≤ |q|+|k| * |p| := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (unit_sq ht)) le_rfl
  refine (mul_le_mul (Zbound hp ht.1 ..) h (abs_nonneg _) (by positivity)).trans ?_
  unfold ceiling
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

theorem second_bound (hp : 0 < p) (ht : t ∈ Ioc (0:ℝ) 1) (d q k : ℝ) :
    ‖second d p q k t‖ ≤ ceiling p q k := by
  have hz := Znn d p q t
  have hm := Mnn d p q t
  have h1 := mul_le_mul (Zbound hp ht.1 d q) (add_le_add_left (unit_sq ht) (k^2))
    (by positivity) (by positivity)
  have h2 := mul_le_mul (ZMbound hp ht.1 d q)
    ((drift_bound hp q k t).trans (add_le_add_left (unit_sq ht) (k^2)))
    (by positivity) (by positivity)
  rw [second,Real.norm_eq_abs]
  have hh : 0 ≤ drift p q k t ^2/(p^2+q^2*t^2) := by positivity
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  refine (add_le_add h1 h2).trans ?_
  rw [←add_mul,←add_div,show (4:ℝ)+128=132 by norm_num,ceiling]
  exact le_add_of_nonneg_left (by positivity)

end BOne.Bend

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact homogeneous price test. All weights and prices are scaled by
40000, all auxiliary tau coefficients by 1000. No floating point and no
oracle for the signs of coefficients. -/
noncomputable section
namespace Word3.Price

def den (x y z : ℝ) := (x+y)*(y+z)*(z+x)
def S (x y z : ℝ) := (x+y+z)*x*(y+z)
def excess (x y z : ℝ) := 2*x*y*z
def T (x y z : ℝ) := 2*S x y z - excess x y z
def D (x y z : ℝ) := 671*T x y z + 1178*T y z x + 1000*T z x y
def H (x y z : ℝ) := T x y z*T y z x*T z x y
def J (x y z : ℝ) := 50948*den x y z - (5309*S x y z + 5704*S y z x + 7580*S z x y)
def A (x y z : ℝ) :=
  17728^2*1178*1000*T y z x*T z x y +
  37727^2*1000*671*T z x y*T x y z +
  30617^2*671*1178*T x y z*T y z x
def K : ℝ := (671+1178+1000)^2 - 2*(671^2 + 1178^2 + 1000^2)
def B (x y z : ℝ) :=
  4*(1178*1000*T y z x*T z x y*(S x y z)^2 +
    1000*671*T z x y*T x y z*(S y z x)^2 +
    671*1178*T x y z*T y z x*(S z x y)^2) -
    excess x y z * H x y z * K

def P (x y z : ℝ) :=
  4*671*1178*1000*D x y z * H x y z * (J x y z)^2 - A x y z * B x y z

theorem gap_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ J x y z := by
  unfold J den S
  ring_nf
  positivity

theorem gap_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < J x y z := by
  unfold J den S
  ring_nf
  positivity

end Word3.Price

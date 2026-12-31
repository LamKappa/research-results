import BOne.GaussCross

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! The alternating sum is an upper bound for the empty event.
The difference is exactly the all-hit event. -/
def two (p q a : ℝ) := 1-p-q+a
def three (p q r a b c : ℝ) := 1-p-q-r+a+b+c

variable {U : Type} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {p q r a b c : U → ℝ}

theorem two_integral (hp : Integrable p μ) (hq : Integrable q μ) (ha : Integrable a μ) :
    (∫ x, two (p x) (q x) (a x) ∂μ) =
      μ.real univ - (∫ x, p x ∂μ) - (∫ x, q x ∂μ) + (∫ x, a x ∂μ) := by
  unfold two
  rw [integral_add (show Integrable (fun x => 1-p x-q x) μ from
      ((integrable_const _).sub hp).sub hq) ha,integral_sub
      (show Integrable (fun x => 1-p x) μ from (integrable_const _).sub hp) hq,
    integral_sub (integrable_const _) hp,integral_const,smul_eq_mul,mul_one]

theorem three_integral (hp : Integrable p μ) (hq : Integrable q μ) (hr : Integrable r μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    (∫ x, three (p x) (q x) (r x) (a x) (b x) (c x) ∂μ) =
      μ.real univ - (∫ x, p x ∂μ) - (∫ x, q x ∂μ) - (∫ x, r x ∂μ) +
        (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + (∫ x, c x ∂μ) := by
  have h1 : Integrable (fun x => 1-p x) μ := (integrable_const _).sub hp
  have h2 : Integrable (fun x => 1-p x-q x) μ := h1.sub hq
  have h3 : Integrable (fun x => 1-p x-q x-r x) μ := h2.sub hr
  have h4 : Integrable (fun x => 1-p x-q x-r x+a x) μ := h3.add ha
  have h5 : Integrable (fun x => 1-p x-q x-r x+a x+b x) μ := h4.add hb
  rw [show (fun x => three (p x) (q x) (r x) (a x) (b x) (c x)) =
      (fun x => 1-p x-q x-r x+a x+b x+c x) from rfl,integral_add h5 hc,
    integral_add h4 hb,integral_add h3 ha,integral_sub h2 hr,integral_sub h1 hq,
    integral_sub (integrable_const _) hp,integral_const,smul_eq_mul,mul_one]

theorem three_int (hp : Integrable p μ) (hq : Integrable q μ) (hr : Integrable r μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    Integrable (fun x => three (p x) (q x) (r x) (a x) (b x) (c x)) μ :=
  ((((((integrable_const _).sub hp).sub hq).sub hr).add ha).add hb).add hc

def void (u v w x y z : ℝ) := (1-hit u x)*(1-hit v y)*(1-hit w z)
def expected (x y z a b c : ℝ) := three (tail x) (tail y) (tail z)
  (jointProb a y z) (jointProb b z x) (jointProb c x y)
def upper (u v w x y z : ℝ) := three (hit u x) (hit v y) (hit w z)
  (hit v y * hit w z) (hit w z * hit u x) (hit u x * hit v y)

theorem bonferroni (u v w x y z : ℝ) :
    void u v w x y z = upper u v w x y z - hit u x*hit v y*hit w z := by
  unfold void upper three
  ring

theorem empty_bound (u v w x y z : ℝ) :
    0 ≤ void u v w x y z ∧ void u v w x y z ≤ upper u v w x y z := by
  constructor
  · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hit_bounds ..).2)
      (sub_nonneg.mpr (hit_bounds ..).2)) (sub_nonneg.mpr (hit_bounds ..).2)
  rw [bonferroni]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (hit_bounds ..).1 (hit_bounds ..).1)
    (hit_bounds ..).1)

theorem no_three {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u v w x y z : ℝ} (h : a*u+b*v+c*w ≤ a*x+b*y+c*z) :
    void u v w x y z = upper u v w x y z := by
  rw [bonferroni]
  suffices hit u x*hit v y*hit w z=0 by rw [this,sub_zero]
  unfold hit
  split_ifs <;> simp
  nlinarith

end BOne.Gauss

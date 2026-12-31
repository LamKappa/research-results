import BOne.GainTent
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! Normalize the common fee by v=1/(1+s). Only derivatives in the
open interval are tested. No exchange of a derivative and an integral. -/
open MeasureTheory
def Segment (F : ℝ → ℝ → ℝ) :=
  (∀ v ∈ Icc (0:ℝ) 1, Leg (F v)) ∧
  ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun v => F v t) (Icc 0 1)

structure Motion (F : ℝ → ℝ → ℝ) (h : ℝ) (D : ℝ → ℝ → ℝ) : Prop where
  zero : ∀ d, 0 < d → D d 0 = 0
  cont : ∀ d, 0 < d → ContinuousOn (D d) (Icc 0 1)
  deriv : ∀ d, 0 < d → ∀ v ∈ Ioo (0:ℝ) 1, HasDerivAt (D d) (charge (F v) h v d) v
  endpt : ∀ d, 0 < d →
    4*g (F 0) h * (2*D (d/2) 1-D d 1) ≤ (D d 1)^2

variable {F D : ℝ → ℝ → ℝ} {h d : ℝ} (hf : Segment F) (hh : 0 < h)
  (m : Motion F h D) (hd : 0 < d)
def M (F : ℝ → ℝ → ℝ) (h : ℝ) := ∫ v in (0:ℝ)..1, k (F v) h
def twist (D : ℝ → ℝ → ℝ) (d v : ℝ) := 2*D (d/2) v - D d v

include hf hh
theorem k_cont : ContinuousOn (fun v => k (F v) h) (Icc 0 1) :=
  continuousOn_const.mul ((hf.2 _ (by positivity)).sub (hf.2 _ (by positivity)))

theorem g_cont : ContinuousOn (fun v => g (F v) h) (Icc 0 1) :=
  (hf.2 _ (by positivity)).sub (hf.2 _ zero_le_one)

include m hd
theorem delta_bounds : 0 ≤ D d 1 ∧ D d 1 ≤ d*M F h := by
  have q (v) (hv : v ∈ Ioo (0:ℝ) 1) := borders (hf.1 _ (Ioo_subset_Icc_self hv)) hh hv hd
  have r := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    zero_le_one (m.cont d hd) (fun v hv => (m.deriv d hd v hv).hasDerivWithinAt)
    (φ:=fun _ => 0) (continuousOn_const.integrableOn_Icc) (fun v hv => (q v hv).1)
  have s := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    zero_le_one (m.cont d hd) (fun v hv => (m.deriv d hd v hv).hasDerivWithinAt)
    (φ:=fun v => d*k (F v) h)
    (continuousOn_const.mul (k_cont hf hh)).integrableOn_Icc (fun v hv => (q v hv).2)
  rw [intervalIntegral.integral_const_mul,m.zero _ hd,sub_zero] at s
  exact ⟨by simpa [m.zero _ hd] using r,s⟩

omit hf hh in
theorem twist_le {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (a b : ℝ) (hr : ∀ v ∈ Ioo x y, a*v+b ≤ bend (F v) h v d) :
    (a*(y^2-x^2)/2 + b*(y-x)) ≤ twist D d y - twist D d x := by
  have h1 : 0 < d/2 := by positivity
  have ht : ContinuousOn (twist D d) (Icc x y) :=
    (continuousOn_const.mul ((m.cont _ h1).mono (Icc_subset_Icc hx hy))).sub ((m.cont _ hd).mono
      (Icc_subset_Icc hx hy))
  have h2 (v) (hv : v ∈ Ioo x y) : HasDerivAt (twist D d) (bend (F v) h v d) v := by
    have hv' := Ioo_subset_Ioo hx hy hv
    exact ((m.deriv _ h1 v hv').const_mul 2).sub (m.deriv _ hd v hv')
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hxy ht
    (fun v hv => (h2 v hv).hasDerivWithinAt) (φ:=fun v => a*v+b)
    (show ContinuousOn (fun v => a*v+b) _ by fun_prop).integrableOn_Icc hr
  have hv (u : ℝ) : HasDerivAt (fun v => a*v^2/2+b*v) (a*u+b) u := by
    convert! ((((hasDerivAt_id' u).pow 2).const_mul a).div_const 2).add
      ((hasDerivAt_id' u).const_mul b) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hv v)
    ((show Continuous (fun v : ℝ => a*v+b) by fun_prop).intervalIntegrable x y)] at hi
  linarith only [hi]

end BOne.Gain

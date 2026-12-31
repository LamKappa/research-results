import BOne.TiltWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Tilt
open Gauss Planar Filter Real Set

/-! A global bound for angle motion uses a lower bound for the
sine only at the starting angle. No hypothesis is imposed on the
angle after moving, so endpoints are included. -/
variable {a b c i j k : ℝ}

theorem angle_cost (ha : a ∈ Icc (0:ℝ) π) (hb : b ∈ Icc (0:ℝ) π) :
    2*sin a*((2*π)⁻¹*|a-b|) ≤ |cos a-cos b| := by
  have hh : 0 ≤ sin ((a+b)/2) := sin_nonneg_of_mem_Icc
    ⟨by linarith only [ha.1,hb.1],by linarith only [ha.2,hb.2]⟩
  have hs : sin a ≤ 2*sin ((a+b)/2) := by
    refine (le_add_of_nonneg_right (sin_nonneg_of_mem_Icc hb)).trans ?_
    rw [sin_add_sin]
    exact mul_le_of_le_one_right (by positivity) (cos_le_one _)
  have hδ : 2*((2*π)⁻¹*|a-b|) ≤ |sin ((a-b)/2)| := by
    have he : |(a-b)/2| ≤ π/2 := abs_le.mpr
      ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩
    apply le_trans _ (mul_abs_le_abs_sin he)
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact le_of_eq (by ring)
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_nonneg hh,abs_of_pos (show (0:ℝ)<2 by norm_num),
    mul_comm 2 (sin a),mul_assoc]
  exact mul_le_mul hs hδ (by positivity) (by positivity)

def energy (l m n : ℝ) := l^2+m^2+n^2
def drift (i j k l m n : ℝ) := i*l+j*m+k*n
def allowance (ε C τ : ℝ) := ε*C*τ^3/24

structure Close (r s t a b c i j k ε C τ : ℝ) : Prop where
  tri : Triangle a b c i j k
  sum : i+j+k=1
  he : 0 < ε
  hc : 0 < C
  ht : 0 < τ
  hi : τ ≤ i
  hj : τ ≤ j
  hk : τ ≤ k
  ha : τ ≤ sin a
  hb : τ ≤ sin b
  hg : τ ≤ sin c
  xi : |i-r| ≤ allowance ε C τ
  xj : |j-s| ≤ allowance ε C τ
  xk : |k-t| ≤ allowance ε C τ

variable {r s t ε C τ l m n : ℝ}

theorem energy_nn (l m n : ℝ) : 0 ≤ energy l m n := by unfold energy;positivity

theorem Close.cycle (q : Close r s t a b c i j k ε C τ) :
    Close s t r b c a j k i ε C τ :=
  ⟨q.tri.cycle,by linarith only [q.sum],q.he,q.hc,q.ht,q.hj,q.hk,q.hi,
    q.hb,q.hg,q.ha,q.xj,q.xk,q.xi⟩

theorem Close.allow (q : Close r s t a b c i j k ε C τ) :
    0 < allowance ε C τ :=
  div_pos (mul_pos (mul_pos q.he q.hc) (pow_pos q.ht 3)) (by norm_num)

theorem drift_cycle (i j k l m n : ℝ) : drift j k i m n l=drift i j k l m n := by
  unfold drift;ring

theorem energy_cycle (l m n : ℝ) : energy m n l=energy l m n := by unfold energy;ring

theorem Close.perturb (q : Close r s t a b c i j k ε C τ)
    (hn : drift r s t l m n ≤ 0) :
    drift i j k l m n ≤ allowance ε C τ * (|l|+|m|+|n|) := by
  have ub {x y : ℝ} (h : |x| ≤ allowance ε C τ) :
      x*y ≤ allowance ε C τ*|y| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  unfold drift at hn ⊢
  linarith only [hn,ub (y:=l) q.xi,ub (y:=m) q.xj,ub (y:=n) q.xk]

end BOne.Tilt

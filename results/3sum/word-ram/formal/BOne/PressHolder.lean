import BOne.PressTilt
import Mathlib.Analysis.MeanInequalities

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! The reciprocal pressure in a single variable. -/
variable {a b c d t x y u v : ℝ}

theorem dual_geometric (ha : 0 < a) (hb : a < 1)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mid t (x^a*u^(1-a)) (y^a*v^(1-a)) ≤
      (mid t x y)^a * (mid t u v)^(1-a) := by
  let L := mid t x y
  let R := mid t u v
  have hL : 0 < L := mid_pos ht hx hy
  have hR : 0 < R := mid_pos ht hu hv
  have h (i j : ℝ) (hi : 0 < i) (hj : 0 < j) :
      (i^a*j^(1-a))/(L^a*R^(1-a)) ≤ a*(i/L)+(1-a)*(j/R) := by
    have q := Real.geom_mean_le_arith_mean2_weighted ha.le (sub_nonneg.mpr hb.le)
      (div_nonneg hi.le hL.le) (div_nonneg hj.le hR.le) (by ring)
    rwa [Real.div_rpow hi.le hL.le,Real.div_rpow hj.le hR.le,
      div_mul_div_comm] at q
  apply (div_le_one (show 0 < L^a*R^(1-a) by positivity)).mp
  have q := add_le_add (mul_le_mul_of_nonneg_left (h x u hx hu) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (h y v hy hv) ht.1)
  rw [mid,add_div,mul_div_assoc (1-t),mul_div_assoc t]
  refine q.trans_eq ?_
  have he : (1-t)*(a*(x/L)+(1-a)*(u/R)) + t*(a*(y/L)+(1-a)*(v/R)) =
      a*(mid t x y/L)+(1-a)*(mid t u v/R) := by unfold mid;ring
  rw [he,div_self hL.ne',div_self hR.ne']
  ring

def expCost (d a q : ℝ) := Real.exp (-q/(d*(1-a)))

theorem expCost_exact (ha : 0 < a) (hb : a < 1) (hd : 0 < d) (hu : 0 < u) (hx : 0 < x) :
    u⁻¹ = ((u⁻¹*x)^a⁻¹)^a * (expCost d a (d*Real.log x))^(1-a) := by
  rw [Real.rpow_inv_rpow (by positivity) ha.ne',expCost,←Real.exp_mul]
  have hp := sub_pos.mpr hb
  rw [show -(d*Real.log x)/(d*(1-a))*(1-a) = -Real.log x by field_simp,
    Real.exp_neg,Real.exp_log hx,mul_assoc,mul_inv_cancel₀ hx.ne',mul_one]

theorem expCost_bound (_ha : 0 < a) (hb : a < 1) (hd : 0 < d) (hx : 0 < x)
    (hu : 0 < u) (hv : 0 < v) {q : ℝ} (h : d*Real.log (u⁻¹*x^a) ≤ q)
    (he : u ≤ x^a*v^(1-a)) : expCost d a q ≤ v := by
  rw [expCost,←Real.le_log_iff_exp_le hv,div_le_iff₀ (mul_pos hd (sub_pos.mpr hb))]
  have hlog := Real.log_le_log hu he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hx,Real.log_rpow hv] at hlog
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hx,Real.log_inv] at h
  linarith only [h,mul_le_mul_of_nonneg_left hlog hd.le]

end BOne.Press

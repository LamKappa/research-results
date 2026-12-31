import BOne.GaussDilation
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Normalized radial tail kernel. Its reciprocal dimension can be
zero. The limit at zero is represented by an ordinary divided
difference of log at one. -/
variable {w q : ℝ}

def density (w q : ℝ) := (1+w)*radial w q/(1+w*q)
def slope (w q : ℝ) := (1+3*w)*q/(1+w*q)

theorem radial_rep (h : 0 < 1+w*q) :
    radial w q = Real.exp (-(1+w)/2*q*dslope Real.log 1 (1+w*q)) := by
  by_cases hw : w=0
  · subst w
    rw [radial,ite_eq_left rfl,zero_mul,add_zero,dslope_same,deriv_log]
    congr 1
    ring
  have he := sub_smul_dslope Real.log 1 (1+w*q)
  rw [smul_eq_mul,add_sub_cancel_left,log_one,sub_zero] at he
  rw [radial,ite_eq_right hw,Real.rpow_def_of_pos h,←he]
  congr 1
  field_simp

theorem radial_cont (h : 0 < 1+w*q) :
    ContinuousAt (fun x : ℝ × ℝ => radial x.1 x.2) (w,q) := by
  let f := fun x : ℝ × ℝ => 1+x.1*x.2
  have hf : ContinuousAt f (w,q) := by unfold f;fun_prop
  have hd : ContinuousAt (dslope Real.log 1) (1+w*q) := by
    rcases eq_or_ne (1+w*q) 1 with e|e
    · rw [e]
      exact continuousAt_dslope_same.mpr (differentiableAt_log (by norm_num))
    exact (continuousAt_dslope_of_ne e).mpr (continuousAt_log h.ne')
  have hs : ContinuousAt (fun x : ℝ × ℝ => dslope Real.log 1 (f x)) (w,q) :=
    hd.comp (f:=f) hf
  have hc : ContinuousAt (fun x : ℝ × ℝ => Real.exp
      (-(1+x.1)/2*x.2*dslope Real.log 1 (f x))) (w,q) :=
    ((show ContinuousAt (fun x : ℝ × ℝ => -(1+x.1)/2*x.2) (w,q) by fun_prop).mul hs).rexp
  apply hc.congr
  filter_upwards [hf.eventually (lt_mem_nhds (show 0 < f (w,q) from h))]
    with x hx using (radial_rep hx).symm

theorem radial_pos (hw : 0 ≤ w) (hq : 0 ≤ q) : 0 < radial w q := by
  rw [radial_rep (by positivity)]
  positivity

theorem density_pos (hw : 0 ≤ w) (hq : 0 ≤ q) : 0 < density w q :=
  div_pos (mul_pos (by positivity) (radial_pos hw hq)) (by positivity)

theorem radial_zero (w : ℝ) : radial w 0=1 := by simp [radial]

theorem diff (hw : 0 ≤ w) (hq : 0 ≤ q) :
    HasDerivAt (radial w) (-density w q/2) q := by
  rcases hw.eq_or_lt with e|e
  · subst w
    have hh := (((hasDerivAt_id' q).neg).div_const 2).exp
    rw [density,show radial 0 = (fun u => Real.exp (-u/2)) by funext u;simp [radial]]
    convert! hh using 1
    simp only [Pi.neg_apply,zero_mul,add_zero,one_mul,div_one]
    ring
  let m := -(1+w)/(2*w)
  have hp : 0 < 1+w*q := by positivity
  have hd := (((hasDerivAt_id' q).const_mul w).const_add 1).rpow_const (p:=m) (.inl hp.ne')
  rw [density,show radial w=(fun u => (1+w*u)^m) by funext u;rw [radial,ite_eq_right e.ne']]
  simp only [mul_one,Real.rpow_sub hp,Real.rpow_one] at hd
  convert! hd using 1
  unfold m
  field_simp

theorem density_cont (h : 0 < 1+w*q) :
    ContinuousAt (fun x : ℝ × ℝ => density x.1 x.2) (w,q) := by
  have hl := radial_cont h
  unfold density
  exact ((continuousAt_const.add continuousAt_fst).mul hl).div
    (continuousAt_const.add (continuousAt_fst.mul continuousAt_snd)) h.ne'

end BOne.Gauss

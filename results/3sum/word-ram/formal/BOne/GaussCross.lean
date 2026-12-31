import BOne.GaussMix

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

variable {U : Type} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {w : ℝ} {b : U → ℝ}

@[fun_prop] theorem joint_meas {f g h : U → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable (fun x => jointProb (f x) (g x) (h x)) :=
  joint_continuous.measurable.comp (hf.prodMk (hg.prodMk hh))

theorem double_int {f g h : U → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) :
    Integrable (fun u => jointProb (f u) (g u) (h u)) μ :=
  bounded (joint_meas hf hg hh) (c:=1) (fun x => by
    rw [Real.norm_of_nonneg (two_bounds ..).1]
    exact (two_bounds ..).2)

theorem Mixture.double (D : Mixture μ w b) (x y : ℝ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) π) :
    (∫ u, jointProb a (b u*x) (b u*y) ∂μ) = μ.real univ * jointTail w x y a := by
  have hb := D.meas
  let t := fun u => tail (b u*x)+tail (b u*y)-1
  have hi : Integrable t μ := ((single_int (hb.mul_const x)).add
    (single_int (hb.mul_const y))).sub (integrable_const _)
  have ht : ∫ u, t u ∂μ = μ.real univ * (solo w x+solo w y-1) := by
    unfold t
    rw [integral_sub (show Integrable (fun u => tail (b u*x)+tail (b u*y)) μ from
        (single_int (hb.mul_const x)).add (single_int (hb.mul_const y)))
        (integrable_const _),integral_add (single_int (hb.mul_const _))
        (single_int (hb.mul_const _)),D.single,D.single,integral_const,smul_eq_mul]
    ring
  have hmax : ∫ u, max 0 (t u) ∂μ = μ.real univ * max 0 (solo w x+solo w y-1) := by
    rw [mul_max_of_nonneg _ _ measureReal_nonneg,mul_zero,←ht]
    rcases le_total (-x) y with h|h
    · have he : ∀ u, t u ≤ 0 := by
        intro u
        have h' := mul_le_mul_of_nonneg_left h (D.nn u)
        rw [mul_neg] at h'
        unfold t
        linarith only [reflection (b u*x),tail_anti h']
      simp_rw [fun u => max_eq_left (he u),integral_zero,max_eq_left (integral_nonpos he)]
    have he : ∀ u, 0 ≤ t u := by
      intro u
      have h' := mul_le_mul_of_nonneg_left h (D.nn u)
      rw [mul_neg] at h'
      unfold t
      linarith only [reflection (b u*x),tail_anti h']
    simp_rw [fun u => max_eq_right (he u),max_eq_right (integral_nonneg (μ:=μ) (f:=t) he)]
  have ha' : ∀ u, sector 0 (b u*x) (b u*y) a =
      jointProb a (b u*x) (b u*y) - max 0 (t u) := fun u => by
    rw [scalar_pair _ _ ha]
    exact (add_sub_cancel_left ..).symm
  have hs := D.arc x y ha.1
  simp_rw [ha'] at hs
  have hz : Integrable (fun u => max 0 (t u)) μ := (integrable_const (0:ℝ)).sup hi
  rw [integral_sub (double_int measurable_const (hb.mul_const _) (hb.mul_const _)) hz,hmax] at hs
  rw [jointTail,mul_add,add_comm]
  exact sub_eq_iff_eq_add.mp hs

theorem Mixture.cap (D : Mixture μ w b) {x : ℝ} (hx : 0 ≤ x) :
    μ.real univ * solo w x ≤ μ.real univ * kernel w (x^2) := by
  rw [←D.single,←D.law _ (sq_nonneg _)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun u => (tail_bounds _).1)
  · apply bounded (by have := D.meas; fun_prop) (c:=1)
    intro u
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (b u))])
  filter_upwards with u
  convert tail_cap (mul_nonneg (D.nn u) hx) using 1
  ring_nf

end BOne.Gauss

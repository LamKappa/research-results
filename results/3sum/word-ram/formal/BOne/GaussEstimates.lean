import BOne.GaussKernel

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

variable {w t u : ℝ}

theorem radial_decay (hw : w ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    radial w t ≤ (1+t/2)⁻¹ := by
  rcases hw.1.eq_or_lt with e|e
  · subst w
    rw [radial,ite_eq_left rfl,neg_div,Real.exp_neg]
    apply inv_anti₀ (by positivity)
    simpa [add_comm] using Real.add_one_le_exp (t/2)
  have hu := hw.2
  have he : 1 ≤ (1+w)/(2*w) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hp := one_add_mul_self_le_rpow_one_add
    (s:=w*t) (by linarith only [mul_nonneg e.le ht]) he
  rw [show (1+w)/(2*w)*(w*t)=(1+w)*t/2 by field_simp] at hp
  rw [radial,ite_eq_right e.ne',neg_div,Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) ((show 1+t/2 ≤ 1+(1+w)*t/2 by
    linarith only [mul_nonneg e.le ht]).trans hp)

theorem radial_le_one (hw : w ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) : radial w t ≤ 1 :=
  (radial_decay hw ht).trans (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))

theorem radial_anti (hw : 0 ≤ w) (ht : 0 ≤ t) (h : t < u) : radial w u < radial w t := by
  rcases hw.eq_or_lt with e|e
  · subst w
    simp only [radial,ite_true,Real.exp_lt_exp]
    linarith
  simp only [radial,ite_eq_right e.ne']
  exact Real.rpow_lt_rpow_of_neg (by positivity) (by gcongr) (by
    rw [neg_div];exact neg_neg_of_pos (by positivity))

theorem radial_two (hw : 0 ≤ w) (ht : 0 ≤ t) :
    radial w t/(1+w*t)^2 ≤ ((1+t/4)^2)⁻¹ := by
  rcases hw.eq_or_lt with e|e
  · subst w
    simp only [radial,ite_true,zero_mul,add_zero,one_pow,div_one]
    rw [neg_div,Real.exp_neg]
    apply inv_anti₀ (by positivity)
    have h : 1+t/4 ≤ Real.exp (t/4) := by simpa [add_comm] using Real.add_one_le_exp (t/4)
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq
      (by rw [sq,←Real.exp_add,show t/4+t/4=t/2 by ring])
  have he : 1 ≤ (1+5*w)/(4*w) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hp := one_add_mul_self_le_rpow_one_add
    (s:=w*t) (by linarith only [mul_nonneg e.le ht]) he
  rw [show (1+5*w)/(4*w)*(w*t)=(1+5*w)*t/4 by field_simp] at hp
  have hq : 1+t/4 ≤ (1+w*t)^((1+5*w)/(4*w)) :=
    le_trans (by linarith only [mul_nonneg e.le ht]) hp
  rw [radial,ite_eq_right e.ne',neg_div,Real.rpow_neg (by positivity),
    show ∀ a b : ℝ, a⁻¹/b=(a*b)⁻¹ from fun a b => by rw [mul_inv,div_eq_mul_inv]]
  have heq : ((1+w*t)^((1+5*w)/(4*w)))^2 =
      (1+w*t)^((1+w)/(2*w))*(1+w*t)^2 := by
    rw [←Real.rpow_mul_natCast (by positivity),←Real.rpow_two,←Real.rpow_add (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by positivity) hq 2).trans_eq heq)

theorem slope_inc (hw : 0 ≤ w) (ht : 0 ≤ t) (hu : t ≤ u) : slope w t ≤ slope w u := by
  have hp := ht.trans hu
  rw [slope,slope,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+3*w)]

theorem density_deriv (hw : 0 ≤ w) (ht : 0 ≤ t) :
    HasDerivAt (density w) (-(1+3*w)*density w t/(2*(1+w*t))) t := by
  have hp : 0 < 1+w*t := by positivity
  have hd := ((diff hw ht).const_mul (1+w)).div
    (((hasDerivAt_id' t).const_mul w).const_add 1) hp.ne'
  convert! hd using 1
  unfold density
  field_simp
  ring

end BOne.Gauss

import BOne.BendPointwise

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Integrate the strict scalar inequality using a corrected
primitive. This avoids an integration-by-parts assumption at zero. -/
variable {d p q k t T U a b x y ε : ℝ} {r m s : ℝ}
variable (w : Window p q T U)
variable {F : Fn} {v : Quad}

theorem Regular.area_cont (g : Regular F) (hv : well v) (hT : Span T) :
    ContinuousOn (area F v) (Icc 0 T) := by
  rw [←uIcc_of_le hT.1]
  exact intervalIntegral.continuousOn_primitive_interval' (g.int hv root hT) left_mem_uIcc

theorem Regular.area_deriv (g : Regular F) (hv : well v) (hT : Span T)
    (h : t ∈ Ioo (0:ℝ) T) : HasDerivAt (area F v) (slice F v t) t :=
  intervalIntegral.integral_hasDerivAt_right (g.int hv root ⟨h.1.le,h.2.le.trans hT.2⟩)
    (g.meas v).stronglyMeasurable.stronglyMeasurableAtFilter (g.angular hv t h.1)

def adjusted (d p q m T t : ℝ) :=
  area second (d,p,q,q*m/p) t + step (aspect p q) m T * wall d p q T t -
  correction d p q m T * (area moment (d,p,q,0) t - m * area mass (d,p,q,0) t)

theorem adjusted_cont (d q m : ℝ) (hp : 0 < p) (hT : Span T) :
    ContinuousOn (adjusted d p q m T) (Icc 0 T) :=
  ((good_second.area_cont (v:=(d,p,q,q*m/p)) hp hT).add
      (continuousOn_const.mul (wall_cont d q T hp))).sub
    (continuousOn_const.mul ((good_moment.area_cont (v:=(d,p,q,0)) hp hT).sub
      (continuousOn_const.mul (good_mass.area_cont (v:=(d,p,q,0)) hp hT))))

theorem adjusted_deriv (d q m : ℝ) (hp : 0 < p) (hT : Span T) (h : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (adjusted d p q m T)
      (second d p q (q*m/p) t + step (aspect p q) m T * wallSlope d p q T t -
        correction d p q m T * (Z d p q t*t^2 - m*Z d p q t)) t :=
  ((good_second.area_deriv (v:=(d,p,q,q*m/p)) hp hT h).add
      ((wall_derivative d q T hp h.1).const_mul _)).sub
    (((good_moment.area_deriv (v:=(d,p,q,0)) hp hT h).sub
      ((good_mass.area_deriv (v:=(d,p,q,0)) hp hT h).const_mul m)).const_mul _)

theorem adjusted_zero (d p q m T : ℝ) : adjusted d p q m T 0=0 := by
  simp [adjusted,area,wall_zero]

include w
theorem Window.increasing (d : ℝ) (hm : 0 < m) (hu : m < T^2) :
    StrictMonoOn (adjusted d p q m T) (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (adjusted_cont _ _ _ w.hp w.Tspan)
  intro t ht
  rw [interior_Icc] at ht
  rw [(adjusted_deriv d q m w.hp w.Tspan ht).deriv]
  exact sub_pos.mpr (w.pointwise d hm hu ht)

theorem Window.positive (d : ℝ) :
    0 < both second (d,p,q,q*mean d p q T U/p) T U := by
  let m := mean d p q T U
  let F := adjusted d p q m T
  have h := w.increasing d (w.low d) (w.high d)
  have hz : F 0=0 := adjusted_zero ..
  have ht : 0 < F T := hz.symm.trans_lt
    (h (left_mem_Icc.mpr w.ht.le) (right_mem_Icc.mpr w.ht.le) w.ht)
  have hu : F U ≤ F T := h.monotoneOn ⟨w.lo,w.hi⟩ (right_mem_Icc.mpr w.ht.le) w.hi
  have hm : sumSq d p q T U - m*Bend.weight d p q T U=0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (w.weight d).ne').symm
  have hc := step_pos (w.range (w.low d) (w.high d))
  have hw := mul_nonneg hc.le (wall_nonneg d p q T w.lo)
  change 0 < both second (d,p,q,q*m/p) T U
  change 0 ≤ step (aspect p q) m T * wall d p q T U at hw
  have h0 := congrArg (correction d p q m T * ·) hm
  simp only [F,adjusted,wall_top,mul_zero,sumSq,Bend.weight,both] at ht hu h0 ⊢
  linarith only [ht,hu,hw,h0]

end BOne.Bend

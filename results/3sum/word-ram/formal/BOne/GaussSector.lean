import BOne.GaussEstimates
import BOne.GaussOverlap

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! All angular costs in probability units. The clipping of reciprocal
dimension is a continuous extension outside the interval used. -/
def trim (w : ℝ) := max 0 (min 1 w)
theorem in_trim (w : ℝ) : trim w ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
theorem trim_eq {w : ℝ} (h : w ∈ Icc (0:ℝ) 1) : trim w=w :=
  by rw [trim,min_eq_right h.2,max_eq_right h.1]
def kernel (w q : ℝ) := radial (trim w) (max 0 q)
def integrand (w x y a : ℝ) := kernel w (radius a x y)/(2*π)
def sector (w x y a : ℝ) := ∫ t in (0:ℝ)..a, integrand w x y t

theorem kernel_eq {w q : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (hq : 0 ≤ q) :
    kernel w q=radial w q := by rw [kernel,trim_eq hw,max_eq_right hq]

theorem kernel_bounds (w q : ℝ) : kernel w q ∈ Ioc (0:ℝ) 1 :=
  ⟨radial_pos (in_trim w).1 (le_max_left ..),radial_le_one (in_trim w) (le_max_left ..)⟩

theorem kernel_cont : Continuous (fun z : ℝ × ℝ => kernel z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  have hc : Continuous (fun z : ℝ × ℝ => (trim z.1,max 0 z.2)) := by unfold trim;fun_prop
  exact (radial_cont (show 0 < 1+trim x*max 0 y from
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (in_trim x).1 (le_max_left ..)))).comp
    (f:=fun z : ℝ × ℝ => (trim z.1,max 0 z.2)) (x:=(x,y)) hc.continuousAt

@[fun_prop] theorem kernel_fun {U : Type*} [TopologicalSpace U] {f g : U → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => kernel (f x) (g x)) :=
  kernel_cont.comp (hf.prodMk hg)
@[fun_prop] theorem kernel_meas {U : Type*} [MeasurableSpace U] {f g : U → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => kernel (f x) (g x)) :=
  kernel_cont.measurable.comp (hf.prodMk hg)

theorem integrand_pos (w x y a : ℝ) : 0 < integrand w x y a :=
  div_pos (kernel_bounds ..).1 (by positivity)
theorem integrand_le (w x y a : ℝ) : ‖integrand w x y a‖ ≤ (2*π)⁻¹ := by
  rw [Real.norm_of_nonneg (integrand_pos ..).le,integrand,←one_div]
  exact div_le_div_of_nonneg_right (kernel_bounds ..).2 (by positivity)

theorem angle_meas (w x y : ℝ) : Measurable (integrand w x y) := by
  unfold integrand radius cut
  fun_prop

theorem angle_int (w x y a b : ℝ) : IntervalIntegrable (integrand w x y) volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const : IntervalIntegrable (fun _ => (2*π)⁻¹) volume a b)
    (angle_meas ..).aestronglyMeasurable (Eventually.of_forall (integrand_le w x y))

theorem sector_lip (w x y a b : ℝ) :
    |sector w x y b-sector w x y a| ≤ (2*π)⁻¹*|b-a| := by
  rw [sector,sector,←Real.norm_eq_abs,←intervalIntegral.integral_add_adjacent_intervals
    (angle_int w x y 0 a) (angle_int w x y a b),add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (Eventually.of_forall fun t _ => integrand_le ..)

theorem angle_slope (w x y : ℝ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) π) :
    HasDerivAt (sector w x y) (integrand w x y a) a := by
  have hs := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hc : ContinuousAt (integrand w x y) a := by
    have hd : ContinuousAt (fun t => (w,radius t x y)) a := by
      unfold radius cut;fun_prop (disch:=exact hs.ne')
    exact (kernel_cont.continuousAt.comp hd).div_const _
  exact intervalIntegral.integral_hasDerivAt_right (angle_int w x y 0 a)
    (angle_meas w x y).stronglyMeasurable.stronglyMeasurableAtFilter hc

theorem sector_cont {U : Type*} [TopologicalSpace U] [FirstCountableTopology U]
    {w x y a : U → ℝ} (hw : Continuous w) (hx : Continuous x)
    (hy : Continuous y) (ha : Continuous a) :
    Continuous (fun u => sector (w u) (x u) (y u) (a u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let b := a u
  have h : ContinuousAt (fun v => sector (w v) (x v) (y v) b) u := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound:=fun _ => (2*π)⁻¹)
      (F:=fun v => integrand (w v) (x v) (y v))
      (Eventually.of_forall fun v => (angle_meas ..).aestronglyMeasurable)
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => integrand_le ..)
      intervalIntegrable_const ?_
    refine Eventually.of_forall fun t _ => Continuous.continuousAt ?_
    unfold integrand radius cut
    fun_prop
  have e := (((ha.tendsto u).sub_const b).abs).const_mul (2*π)⁻¹
  rw [show a u-b=0 from sub_self _,abs_zero,mul_zero] at e
  have hi := h.tendsto.sub e
  have hj := h.tendsto.add e
  rw [sub_zero] at hi
  rw [add_zero] at hj
  unfold ContinuousAt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hi hj
  all_goals
    filter_upwards with v
    have he := abs_le.mp (sector_lip (w v) (x v) (y v) b (a v))
    dsimp only [b] at *
    linarith only [he.1,he.2]

end BOne.Gauss

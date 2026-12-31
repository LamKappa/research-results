import BOne.ConeSegments

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Instead of differentiating an integral of a moving maximum,
compare two pressures along a common additive shift. -/
open Press Rectangle
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Infinite K] (T : ConeData X) (A : Prices.Atlas K X) (z : I → X)
  (live : Live T z) (hom : Homogeneous T A) {s t : I → ℝ}

def offset (v : ℝ) := v⁻¹-1
def diff (s t : I → ℝ) (v : ℝ) :=
  if 0 < v then pressure T A z (shift s (offset v)) -
    pressure T A z (shift t (offset v)) else 0

omit [Infinite K] in
theorem diff_zero (s t : I → ℝ) : diff T A z s t 0 = 0 := by simp [diff]
omit [Infinite K] in
theorem at_one (s t : I → ℝ) :
    diff T A z s t 1 = pressure T A z s - pressure T A z t := by
  have e (w : I → ℝ) : shift w (offset 1) = w := by ext;simp [shift,offset]
  rw [diff,ite_eq_left (by norm_num),e,e]

theorem offset_pos {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) : 0 < offset v :=
  sub_pos.mpr ((one_lt_inv₀ hv.1).mpr hv.2)

include live
theorem diff_cont (hs : Press.Pos s) (ht : Press.Pos t) :
    ContinuousOn (diff T A z s t) (Set.Icc 0 1) := by
  intro v hv
  rcases hv.1.eq_or_lt with rfl|vp
  · apply ContinuousWithinAt.mono _ Set.Icc_subset_Ici_self
    rw [←continuousWithinAt_Ioi_iff_Ici]
    have nl : Tendsto offset (𝓝[>] 0) atTop := by
      unfold offset
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero
    have hr := ((unshift T A z live hs).sub (unshift T A z live ht)).comp nl
    rw [sub_self] at hr
    unfold ContinuousWithinAt
    rw [diff_zero]
    refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Function.comp_apply,add_sub_add_right_eq_sub,diff,ite_eq_left (show 0 < u from hu)]
  have ho : 0 ≤ offset v := sub_nonneg.mpr ((one_le_inv₀ vp).mpr hv.2)
  have cx (w : I → ℝ) : ContinuousAt (fun u => shift w (offset u)) v := by
    unfold shift offset
    have := vp.ne'
    fun_prop
  have c (w : I → ℝ) (hw : Press.Pos w) :
      ContinuousAt (fun u => pressure T A z (shift w (offset u))) v :=
    (pressure_cont T A z live (shift_pos hw ho)).comp (f:=fun t => shift w (offset t)) (cx w)
  refine ((c s hs).sub (c t ht)).congr ?_ |>.continuousWithinAt
  filter_upwards [lt_mem_nhds vp] with u hu
  simp only [Pi.sub_apply,diff,ite_eq_left (show 0 < u from hu)]

include hom
theorem derivative (hs : Press.Pos s) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u => pressure T A z (shift s u)) (-values T A z (shift s r)) r := by
  refine Energy.of_right (g:=fun u => -values T A z (shift s u))
    ((shifted_cont T A z live hs).mono Set.Ioi_subset_Ici_self) ?_
    (fun u hu => along T A z live hom s u (shift_pos hs hu.le)) hr
  intro u hu
  have hc : ContinuousAt (shift s) u := by unfold shift;fun_prop
  have hm := continuous_fee T z hc (shift_pos hs (show 0 < u from hu).le)
  exact (((rate_continuous T A).continuousAt.comp hm).neg).continuousWithinAt

theorem diff_deriv (hs : Press.Pos s) (ht : Press.Pos t) {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (diff T A z s t)
      ((values T A z (shift s (offset v)) - values T A z (shift t (offset v)))/v^2) v := by
  have ho : HasDerivAt offset (-(1:ℝ)/v^2) v := by
    exact ((hasDerivAt_id' v).inv hv.1.ne').sub_const 1
  have hs' := derivative T A z live hom hs (offset_pos hv)
  have ht' := derivative T A z live hom ht (offset_pos hv)
  have h := (hs'.sub ht').comp v ho
  rw [show ∀ a b : ℝ, (-a- -b)*(-(1:ℝ)/v^2)=(a-b)/v^2 by intros;ring] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hv.1] with w hw
  simp only [Pi.sub_apply,diff,ite_eq_left (show 0 < w from hw),Function.comp_apply]

end BOne.Radial

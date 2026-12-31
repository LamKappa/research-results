import BOne.ConePressure
import BOne.ConeFalling
import BOne.PressResult

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! The four-pressure difference has a signed right derivative
and tends to zero at infinite common fee. -/
open Press

theorem decay {g h : ℝ → ℝ} (hc : ContinuousOn g (Set.Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt g (h t) (Set.Ioi t) t)
    (hn : ∀ t, 0 ≤ t → h t ≤ 0)
    (hl : Tendsto g atTop (𝓝 0)) : 0 ≤ g 0 := by
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hc' : ContinuousOn g (Set.Icc 0 t) := hc.mono Set.Icc_subset_Ici_self
  exact image_le_of_deriv_right_le_deriv_boundary (f':=h) hc'
    (fun u hu => (hd u hu.1).Ici_of_Ioi)
    (B:=fun _ => g 0) (B':=fun _ => 0) le_rfl continuousOn_const
    (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt)
    (fun u hu => hn u hu.1) ⟨ht,le_rfl⟩

variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Infinite K]
  (T : ConeData X) (A : Prices.Atlas K X) (x : I → X)
  (live : Live T x) {s t : I → ℝ}

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem shift_pos (hs : Pos s) {r : ℝ} (hr : 0 ≤ r) :
    Pos (shift s r) := fun i => add_pos_of_pos_of_nonneg (hs i) hr

include live

theorem unshift (hs : Pos s) :
    Tendsto (fun u => pressure T A x (shift s u) + rate T A x * Real.log u)
      atTop (𝓝 (pressure T A x (fun _ => 1))) := by
  let w := fun (u : ℝ) i => s i/u+1
  have hl : Tendsto w atTop (𝓝 (fun _ => 1)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hd : Tendsto (fun u : ℝ => s i/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [w,zero_add] using hd.add_const 1
  apply ((pressure_cont T A x live (fun _ => one_pos)).tendsto.comp hl).congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  have he : shift s u = u • w u := by
    funext i
    change s i+u = u*(s i/u+1)
    field_simp
  have hp : Pos (w u) := fun i => add_pos (div_pos (hs i) hu) one_pos
  rw [he,scale_Q T A x live hp hu,sub_add_cancel]
  rfl

theorem shifted_cont (hs : Pos s) :
    ContinuousOn (fun u => pressure T A x (shift s u)) (Set.Ici 0) := by
  intro r hr
  have hh : Continuous (shift s) := by unfold shift;fun_prop
  exact ((pressure_cont T A x live (shift_pos hs hr)).comp (hh.continuousAt)).continuousWithinAt

theorem submodular (hom : Homogeneous T A) (disc : Disciplined A) :
    Falling (pressure T A x) := by
  intro s t hs hle i he u hu
  have ht : Pos t := fun i => (hs i).trans_le (hle i)
  let j := bump i u
  have ps := pos_bump hs i hu.le
  have pt := pos_bump ht i hu.le
  let F v r := pressure T A x (shift v r)
  let D v r := values T A x (shift v r)
  let g r := (F (s+j) r - F (t+j) r) + (F t r - F s r)
  let h r := (-D (s+j) r - (-D (t+j) r)) + (-D t r - (-D s r))
  have hc : ContinuousOn g (Set.Ici 0) :=
    ((shifted_cont T A x live ps).sub (shifted_cont T A x live pt)).add
      ((shifted_cont T A x live ht).sub (shifted_cont T A x live hs))
  have hd (r) (hr : 0 ≤ r) : HasDerivWithinAt g (h r) (Set.Ioi r) r := by
    have k (v : I → ℝ) (hv : Pos v) := along T A x live hom v r (shift_pos hv hr)
    exact ((k _ ps).sub (k _ pt)).add ((k _ ht).sub (k _ hs))
  have hn (r) (hr : 0 ≤ r) : h r ≤ 0 := by
    have hh := falling T A x disc (shift s r) (shift t r) (shift_pos hs hr)
      (fun i => add_le_add (hle i) le_rfl) i (by simp [shift,he]) u hu
    have e (y) : shift y r + bump i u = shift (y+j) r := by
      funext k
      simp only [shift,Pi.add_apply,j]
      ring
    rw [e,e] at hh
    unfold h D
    linarith only [hh]
  have hl : Tendsto g atTop (𝓝 0) := by
    have late {y z : I → ℝ} (py : Press.Pos y) (pz : Press.Pos z) :
        Tendsto (fun r => F y r-F z r) atTop (𝓝 0) := by
      simpa only [F,add_sub_add_right_eq_sub,sub_self]
        using (unshift T A x live py).sub (unshift T A x live pz)
    simpa only [zero_add] using! (late ps pt).add (late ht hs)
  have hh := decay hc hd hn hl
  have e (s : I → ℝ) : shift s 0 = s := by ext;simp [shift]
  simp only [g,F,j,e] at hh
  linarith only [hh]

end BOne.Radial

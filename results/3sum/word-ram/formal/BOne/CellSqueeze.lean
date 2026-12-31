import BOne.CellSeries

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Scalar convergence under two-sided cell bounds. All quantities
are normalized by the total mass of the same sample. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}
variable {d x y a : ℕ → ℝ} {z s t b : ℝ}

theorem limit_solo (hd : Approaches d z) (hx : Approaches x s) :
    Approaches (fun n => solo (d n) (x n)) (solo z s) := by
  have hc : Continuous (fun p : ℝ × ℝ => solo p.1 p.2) :=
    solo_cont continuous_fst continuous_snd
  exact (hc.tendsto (z,s)).comp (hd.prodMk_nhds hx)

theorem limit_joint (hd : Approaches d z) (hx : Approaches x s) (hy : Approaches y t)
    (ha : Approaches a b) :
    Approaches (fun n => jointTail (d n) (x n) (y n) (a n)) (jointTail z s t b) := by
  have hc : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      jointTail p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    jointTail_cont (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact (hc.tendsto (z,s,t,b)).comp (hd.prodMk_nhds (hx.prodMk_nhds (hy.prodMk_nhds ha)))

theorem limit_kernel (hd : Approaches d z) (hx : Approaches x s) :
    Approaches (fun n => kernel (d n) ((x n)^2)) (kernel z (s^2)) :=
  (kernel_cont.tendsto (z,s^2)).comp (hd.prodMk_nhds (hx.pow 2))

theorem limit_rate (hr : Approaches x s) (hs : 0 < s) (ε : ℝ) :
    Approaches (fun n => rate ε (x n)) (rate ε s) :=
  tendsto_const_nhds.max (tendsto_const_nhds.add (tendsto_const_nhds.div hr hs.ne'))

theorem squeeze {F l r : ℕ → ℝ} {b : ℝ}
    (h : ∀ n, l n ≤ F n ∧ F n ≤ r n) (hl : Approaches l b) (hr : Approaches r b) :
    Approaches F b := tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
      (fun n => (h n).1) (fun n => (h n).2)

theorem divide_pair {l r f w : ℝ} (hw : 0 < w) (h : w*l ≤ f ∧ f ≤ w*r) :
    l ≤ f/w ∧ f/w ≤ r :=
  ⟨(le_div_iff₀ hw).mpr (by rw [mul_comm];exact h.1),
    (div_le_iff₀ hw).mpr (by rw [mul_comm];exact h.2)⟩

theorem wobble_limit {f : ℕ → ℝ} (h : Approaches f 0) (x : ℝ) :
    Approaches (fun n => wobble (f n) x) 0 := by
  simpa only [wobble,zero_mul] using h.mul_const (1+|x|)

theorem limit_offset {f : ℕ → ℝ} (hx : Approaches x s) (hf : Approaches f 0) :
    Approaches (fun n => x n+f n) s ∧ Approaches (fun n => x n-f n) s :=
  ⟨by simpa only [add_zero] using hx.add hf,by simpa only [sub_zero] using hx.sub hf⟩

theorem limit_abs {f : ℕ → ℝ} (hx : Approaches x s) (hf : Approaches f 0) :
    Approaches (fun n => |x n|+f n) |s| ∧ Approaches (fun n => max 0 (|x n|-f n)) |s| := by
  refine ⟨(limit_offset hx.abs hf).1,?_⟩
  simpa only [max_eq_right (abs_nonneg s)] using
    (tendsto_const_nhds (x:=(0:ℝ))).max (limit_offset hx.abs hf).2

end BOne.Cell

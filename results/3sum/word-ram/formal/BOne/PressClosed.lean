import BOne.PressBase

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! Upper continuation of a positive polynomial profile. Only its
hypograph is needed. In particular we never take a logarithm of
a vanishing boundary value. -/
variable {I K : Type} [Fintype I] [Field K]
  {s x y : I → ℝ} {d c w : ℝ}

theorem cost_pos [Nonempty I] (hs : Pos s) (hx : Pos x) : 0 < cost s x :=
  sum_pos (fun i _ => mul_pos (hs i) (hx i)) univ_nonempty

theorem norm_cost [Nonempty I] (hs : Pos s) (hx : Pos x) (d : ℝ) :
    cost s ((d/cost s x) • x) = d := by
  rw [cost_mul,div_mul_cancel₀ _ (cost_pos hs hx).ne']

variable {f : Tensor K (Option I) →+* NNReal}

structure Below (f : Tensor K (Option I) →+* NNReal) (x : I → ℝ) (w : ℝ) : Prop where
  nonneg : 0 ≤ x
  pos : 0 < w
  upper : ∀ y : I → ℝ, (∀ i, x i < y i) → w ≤ profile f y

variable [Nonempty I] [DecidableEq I] [Infinite K]
variable (hf : Monotone f)
include hf

theorem Below.of_pos (hx : Pos x) : Below f x (profile f x) :=
  ⟨fun i => (hx i).le, profile_pos hf hx, fun _ hy =>
    (scaling_polynomial f hf).scale_mono hx (fun i => (hy i).le)⟩

theorem Below.mul (h : Below f x w) (hc : 0 < c) : Below f (c • x) (c*w) := by
  refine ⟨fun i => mul_nonneg hc.le (h.nonneg i),mul_pos hc h.pos,?_⟩
  intro y hy
  have hq (i) : x i < (c⁻¹ • y) i := (lt_inv_mul_iff₀ hc).mpr (hy i)
  have hpos (i) := (h.nonneg i).trans_lt (hq i)
  have he : profile f (c • c⁻¹ • y) = c * profile f (c⁻¹ • y) :=
    (scaling_polynomial f hf).scale_smul hpos hc
  rw [smul_inv_smul₀ hc.ne'] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (h.upper _ hq) hc.le

theorem Below.all (h : Below f x w) (hd : 0 < d) (hs : Pos s) :
    d + d*Real.log w - cost s x ≤ price f d s := by
  let r (t : ℝ) (i : I) := x i + t
  have ht : Continuous (fun t => d + d*Real.log w - cost s (r t)) :=
    continuous_const.sub ((cost_cont s).comp (by unfold r;fun_prop))
  have e0 : r 0=x := by ext;simp [r]
  have hu : d+d*Real.log w - cost s (r 0) ≤ price f d s := by
    refine le_of_tendsto (ht.continuousWithinAt (s:=Set.Ioi 0) (x:=0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hi (i) : x i < r t i := lt_add_of_pos_right _ ht'
    have h' : Pos (r t) := fun i => (h.nonneg i).trans_lt (hi i)
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log h.pos (h.upper _ hi)) hd.le
    exact (sub_le_sub (add_le_add le_rfl hlog) le_rfl).trans (bid f hf hd hs h')
  rwa [e0] at hu

theorem Below.normalized (h : Below f x w) (hd : 0 < d)
    (hs : Pos s) (ht : cost s x = d) :
    d * Real.log w ≤ price f d s := by
  have hl := h.all hf hd hs
  rw [ht] at hl
  linarith only [hl]

end BOne.Press

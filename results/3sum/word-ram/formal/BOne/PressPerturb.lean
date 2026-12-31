import BOne.PressBase

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! Simultaneously order chosen optimizers by a small perturbation of
the common fees. The local test is a quadratic upper contact on the
sum of two convex functions. No generic differentiability is used. -/
open Metric
variable {I : Type} [DecidableEq I]

def bump (i : I) (t : ℝ) (j : I) := if j=i then t else 0

theorem perturb (s : I → ℝ) (i : I) :
    Tendsto (fun t : ℝ => s + bump i t) (𝓝[>] 0) (𝓝 s) ∧
    Tendsto (fun t : ℝ => s - bump i t) (𝓝[>] 0) (𝓝 s) := by
  have h : Continuous (bump i) := by
    apply continuous_pi
    intro j
    by_cases hj : j=i <;> simp only [bump,hj,↓reduceIte] <;> fun_prop
  have e : bump i 0 = 0 := by ext;simp [bump]
  have p : Tendsto (bump i) (𝓝[>] 0) (𝓝 0) := by
    rw [←e]
    exact (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ⟨by simpa using p.const_add s,by simpa using p.const_sub s⟩

variable [Fintype I]
def weight (x : I → ℝ) := ∑ i, x i ^ 2

omit [DecidableEq I] in
theorem weight_ge (x : I → ℝ) : ‖x‖^2 ≤ weight x := by
  have h0 : 0 ≤ weight x := sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg x) h0).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (by positivity) h0).mpr
  rw [Real.norm_eq_abs,sq_abs]
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)

theorem weight_bump (x : I → ℝ) (i : I) (t : ℝ) :
    weight (x+bump i t)+weight (x-bump i t) = 2*weight x+2*t^2 := by
  have eq (a b : ℝ) : (a+b)^2+(a-b)^2 = 2*a^2+2*b^2 := by ring
  simp only [weight,←sum_add_distrib,Pi.add_apply,Pi.sub_apply,eq]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  simp [bump,ite_pow]

def Touched (F : (I → ℝ) → ℝ) (x : I → ℝ) :=
  ∃ c : ℝ, ∀ i : I, ∀ᶠ t in 𝓝[>] (0:ℝ),
    F (x+bump i t) + F (x-bump i t) ≤ 2*F x + c*t^2

theorem nearby (F : (I → ℝ) → ℝ) {P : (I → ℝ) → Prop}
    (h : ∀ᶠ x in 𝓝 (0:I → ℝ), P x ∧ ContinuousAt F x) :
    ∃ x, P x ∧ Touched F x := by
  have hb := h.self_of_nhds.2.eventually (gt_mem_nhds (show F 0 < F 0+1 by linarith))
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.and hb)
  let c := 2/r^2
  have hc : 0 < c := by unfold c; positivity
  let G := fun x => F x - c*weight x
  have hG : ContinuousOn G (closedBall 0 r) := by
    apply ContinuousOn.sub
    · exact fun x hx => (hball hx).1.2.continuousWithinAt
    exact (continuous_const.mul (show Continuous weight by unfold weight;fun_prop)).continuousOn
  have hz : (0 : I → ℝ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:I → ℝ) r).exists_isMaxOn ⟨0,hz⟩ hG
  have hi : x ∈ ball (0:I → ℝ) r := by
    rw [mem_ball,dist_zero_right]
    by_contra! hq
    have hu := mul_le_mul_of_nonneg_left
      (((sq_le_sq₀ hr.le (norm_nonneg x)).mpr hq).trans (weight_ge x)) hc.le
    rw [show c*r^2=2 by unfold c;field_simp] at hu
    have ha : F x < F 0+1 := (hball hx).2
    have h0 : F 0 ≤ G x := by simpa [G,weight] using hm hz
    unfold G at h0
    linarith
  refine ⟨x,(hball hx).1.1,2*c,fun i => ?_⟩
  have nb := closedBall_mem_nhds_of_mem hi
  filter_upwards [(perturb x i).1.eventually nb,(perturb x i).2.eventually nb] with t hp hn
  have h1 : G (x+bump i t) ≤ G x := hm hp
  have h2 : G (x-bump i t) ≤ G x := hm hn
  unfold G at h1 h2
  linarith only [h1,h2,congrArg (fun z => c*z) (weight_bump x i t)]

end BOne.Press

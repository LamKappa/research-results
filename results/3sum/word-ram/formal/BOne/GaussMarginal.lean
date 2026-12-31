import BOne.GaussPlane

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace ENNReal NNReal
namespace BOne.Gauss
open MeasureTheory ProbabilityTheory Filter Set WithLp Real

/-! Unitary marginal and continuity of a two-score event. -/

theorem hit_est (x t : ℝ) : ‖hit x t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hit_bounds x t).1]
  exact (hit_bounds _ _).2

theorem hit_le {x a b : ℝ} (h : a ≤ b) : hit x b ≤ hit x a := by
  unfold hit
  split_ifs <;> linarith

theorem avoid {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {x : α} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : f x ≠ g x) : ContinuousAt (fun y => hit (f y) (g y)) x := by
  rcases lt_or_gt_of_ne he with hl|hl
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [hf.tendsto.eventually_lt hg.tendsto hl] with z hz using
      (ite_eq_right hz.not_gt).symm
  apply (continuousAt_const (y:=(1:ℝ))).congr
  filter_upwards [hg.tendsto.eventually_lt hf.tendsto hl] with z hz using (ite_eq_left hz).symm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem marginal {v : E} (hv : ‖v‖=1) (a : ℝ) :
    ∫ x, hit ⟪x,v⟫ a ∂stdGaussian E = tail a := by
  rw [tail,show γ=_ from (projection v hv).symm,integral_map (by fun_prop)
    ((show Measurable (fun x => hit x a) by fun_prop).aestronglyMeasurable)]

theorem two_bounds (a x y : ℝ) : jointProb a x y ∈ Icc (0:ℝ) 1 := by
  apply prob
  intro z
  exact ⟨mul_nonneg (hit_bounds _ _).1 (hit_bounds _ _).1,
    (mul_le_of_le_one_right (hit_bounds _ _).1 (hit_bounds _ _).2).trans (hit_bounds _ _).2⟩

theorem joint_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ => jointProb p.1 p.2.1 p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,x,y⟩
  let F := fun (p : ℝ × ℝ × ℝ) (z : P2) =>
    hit ⟪z,fstAxis⟫ p.2.1 * hit ⟪z,dir p.1⟫ p.2.2
  change Tendsto (fun p => ∫ z, F p z ∂stdGaussian P2) _ _
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun p => (show Measurable (F p) by unfold F;fun_prop).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall fun z => ?_)
    (integrable_const _) ?_
  · unfold F
    rw [norm_mul]
    exact (mul_le_mul (hit_est _ _) (hit_est _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  filter_upwards [no_level fstAxis (norm_ne_zero_iff.mp (unit0.trans_ne one_ne_zero)) x,
    no_level (dir a) (norm_ne_zero_iff.mp ((unit a).trans_ne one_ne_zero)) y] with z hx hy
  have c : Continuous (fun p : ℝ × ℝ × ℝ => ⟪z,dir p.1⟫) := by
    simp only [dir,formula]
    fun_prop
  change ContinuousAt (fun p => F p z) (a,x,y)
  exact (avoid continuousAt_const (continuousAt_fst.comp continuousAt_snd) hx).mul
    (avoid c.continuousAt (continuousAt_snd.comp continuousAt_snd) hy)

theorem joint_angle (x y : ℝ) : Continuous (fun a => jointProb a x y) :=
  joint_continuous.comp (show Continuous (fun a : ℝ => (a,x,y)) by fun_prop)


end BOne.Gauss

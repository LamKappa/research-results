import BOne.CellCenter

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! A single horizontal cut converts a counterexample with arbitrary
thresholds into a strict deficit against the alternating sum. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}
open OAI.LinearAlgebra.SpectralBooks ProbabilityTheory

theorem bias_cut (N : Finset E) (e n : E) :
    bias (insert n N) e = (bias N e).restrict {u | ⟪u,n⟫ ≤ 0} := by
  have hm : MeasurableSet {u : E | ⟪u,n⟫ ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  rw [bias,bias,restrict_withDensity hm,←withDensity_indicator hm]
  apply withDensity_congr_ae
  filter_upwards with x
  by_cases h : ⟪x,n⟫ ≤ 0 <;> simp [Set.indicator,cone,normalConeAtZero,h]

theorem mass_zero (N : Finset E) (e n : E) (h : ∀ᵐ g ∂bias N e, score n g < 0) :
    mass (insert n N) e = 0 := by
  have h0 : ∀ᵐ g ∂bias N e, g ∉ {u | ⟪u,n⟫ ≤ 0} := by
    filter_upwards [h] with g hg
    exact not_le.mpr (neg_neg_iff_pos.mp hg)
  have hn : bias N e {u | ⟪u,n⟫ ≤ 0} = 0 := by simpa using ae_iff.mp h0
  rw [mass_eval,bias_cut,Measure.restrict_eq_zero.mpr hn]
  simp

theorem flat_mono (N : Finset E) (e n : E) (S : Finset (Planar.Product E)) :
    flatProbe (insert n N) e S ≤ flatProbe N e S := by
  have h : normalConeAtZero (bare (insert n N) ∪ S) ⊆ normalConeAtZero (bare N ∪ S) := by
    intro x h u hu
    apply h
    apply (union_subset_union_left (show bare N ⊆ bare (insert n N) from ?_)) hu
    exact insert_subset_insert _ (image_mono _ (subset_insert ..))
  have hi : Integrable (fun x : Planar.Product E => ⟪x,Planar.join e 0⟫) (stdGaussian _) :=
    IsGaussian.integrable_fun_id.inner_const _
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi.pos_part.integrableOn
      (Eventually.of_forall fun _ => le_max_right ..) (Eventually.of_forall fun _ hx => h hx))
    (sqrt_nonneg _)

def Weak (K : Type) [Field K] :=
  ∀ {X E : Type} [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    ∀ (M : Model K X) (H : Frame M.T E) (N : Finset E) (e : E), ‖e‖=1 →
      ∀ (x y z : X) (i j k : E) (r s t : ℝ),
        Rig M H x y z r s t → deficit M H N e x y z i j k r s t ≤ 0

theorem Weak.comparison (W : Weak K) : Comparison K := by
  intro X E _ _ _ _ _ _ _ M H N e he _ x y z u v w r s t D hx hy hz hs i j k
  let n := bary i j k r s t
  have d : Rig M H x y z r s t := ⟨D.hx,D.hy,D.hz,hx,hy,hz,D.ha,D.hb,D.hc,hs,D.stationary⟩
  have h := sub_nonpos.mp (W M H (insert n N) e he x y z i j k r s t d)
  have dg := (from_vectors D.balance D.ha D.hb D.hc (D.hu.trans hx)
    (D.hv.trans hy) (D.hw.trans hz)).2
  have hd : ∀ᵐ g ∂bias (insert n N) e, 0 ≤ r*score i g+s*score j g+t*score k g := by
    filter_upwards [bias_support (insert n N) e] with g hg
    rw [←score_bary]
    exact neg_nonneg.mpr (hg.1 n (mem_insert_self ..))
  rw [←d.anchored N e i j k]
  refine h.trans ?_
  rw [compareAt,←flat_exact _ _ _ _ _ dg D.ha D.hb D.hc D.balance hd]
  exact flat_mono N e n _

end BOne.Cell

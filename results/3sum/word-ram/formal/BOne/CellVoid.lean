import BOne.CellScores

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Gauss Planar MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Finset E) (e : E)
variable {u v w : Plane} {a b c : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem joined_test (i g : E) (p u : Plane) :
    ⟪Planar.join g p,Planar.join i u⟫ ≤ 0 ↔ ¬ score i g < ⟪p,u⟫ := by
  have h : ⟪Planar.join g p,Planar.join i u⟫ = ⟪g,i⟫ + ⟪p,u⟫ := by
    simp [Planar.join,WithLp.prod_inner_apply]
  rw [h,score,not_lt]
  constructor <;> intro h <;> linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pair_keep (u v : Plane) (i j g : E) (p : Plane) :
    keep {Planar.join i u,Planar.join j v} g p =
    two (hit ⟪p,u⟫ (score i g)) (hit ⟪p,v⟫ (score j g))
      (hit ⟪p,u⟫ (score i g)*hit ⟪p,v⟫ (score j g)) := by
  simp only [keep,Set.indicator,normalConeAtZero,Finset.forall_mem_insert,
    Finset.mem_singleton,forall_eq,Set.mem_ofPred_eq,joined_test,Gauss.two,hit]
  split_ifs <;> norm_num <;> tauto

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem triple_keep (u v w : Plane) (i j k g : E) (p : Plane) :
    keep {Planar.join i u,Planar.join j v,Planar.join k w} g p =
    Gauss.void ⟪p,u⟫ ⟪p,v⟫ ⟪p,w⟫ (score i g) (score j g) (score k g) := by
  simp only [keep,Set.indicator,normalConeAtZero,Finset.forall_mem_insert,
    Finset.mem_singleton,forall_eq,Set.mem_ofPred_eq,joined_test,Gauss.void,hit]
  split_ifs <;> norm_num <;> tauto

theorem flat_two (i j : E) (hu : ‖u‖=1) (hv : ‖v‖=1) (hc : ⟪u,v⟫= -cos c) :
    flatProbe N e {Planar.join i u,Planar.join j v} = twoMiss N e i j c := by
  rw [flat_eval,twoMiss_eq]
  apply integral_congr_ae
  filter_upwards with g
  simp only [pair_keep]
  rw [two_integral (hit_score u _) (hit_score v _) (joint_score u v _ _),
    joint_law hu hv hc,marginal hu,marginal hv,probReal_univ]
  rfl

theorem flat_bound (i j k : E) (d : Diagram u v w a b c) :
    flatThree N e u v w i j k ≤ trial N e i j k a b c := by
  rw [flatThree,flat_eval,trial_eq]
  simp only [triple_keep]
  apply integral_mono_of_nonneg _ (trial_int ..)
  · exact Eventually.of_forall fun _ => d.bound _ _ _
  exact Eventually.of_forall fun _ => integral_nonneg fun _ => (empty_bound ..).1

theorem flat_exact (i j k : E) (d : Diagram u v w a b c) {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hb : r • u+s • v+t • w=0)
    (h : ∀ᵐ g ∂bias N e, 0 ≤ r*score i g+s*score j g+t*score k g) :
    flatThree N e u v w i j k = trial N e i j k a b c := by
  rw [flatThree,flat_eval,trial_eq]
  simp only [triple_keep]
  apply integral_congr_ae
  filter_upwards [h] with g hg using d.exact hr hs ht hb hg

end BOne.Cell

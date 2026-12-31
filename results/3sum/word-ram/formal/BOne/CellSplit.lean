import BOne.CellDeficit
import BOne.AxisSplit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Additivity before normalization holds for both the actual
insertion derivative and the full penalized score. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}
variable {n : E} (N : Finset E) (e : E)

theorem split_bias (hn : n ≠ 0) :
    bias (insert n N) e + bias (insert (-n) N) e = bias N e := by
  rw [bias,bias,bias,←withDensity_add_left (cone_meas _ _).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [no_level n hn 0] with g hg
  rcases lt_or_gt_of_ne hg with h|h
  · simp [cone,OAI.LinearAlgebra.SpectralBooks.normalConeAtZero,Set.indicator,
      h.le,h.not_ge]
  simp [cone,OAI.LinearAlgebra.SpectralBooks.normalConeAtZero,Set.indicator,h.le,h.not_ge]

theorem split_mass (hn : n ≠ 0) :
    mass (insert n N) e + mass (insert (-n) N) e = mass N e := by
  simp only [mass_eval,Measure.real]
  rw [←split_bias N e hn,Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem split_compare (hn : n ≠ 0) (i j k : E) (r s t : ℝ) :
    compareAt (insert n N) e i j k r s t + compareAt (insert (-n) N) e i j k r s t =
      compareAt N e i j k r s t := by
  simp only [compareAt,trial_eq]
  rw [←split_bias N e hn,integral_add_measure (trial_int ..) (trial_int ..)]

theorem split_bill (hn : n ≠ 0) (i : E) :
    bill (insert n N) e i + bill (insert (-n) N) e i = bill N e i := by
  unfold bill
  rw [←split_bias N e hn,integral_add_measure
    (bump_int (score_meas i)) (bump_int (score_meas i))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem split_probe (M : Model K X) (H : Frame M.T E) (hn : n ≠ 0) (S : Finset X) :
    probe H M.A (insert n N) e S + probe H M.A (insert (-n) N) e S =
      probe H M.A N e S := by
  have h := Axis.cut M.cat M.A (H.neg n) ((norm_pos_iff.mpr hn).trans_eq (H.len n).symm)
    M.hom M.disc (initial H N S) (H.emb e)
  simp only [probe,base,image_insert,insert_comm M.T.vertex,insert_union] at h ⊢
  exact h

theorem split_deficit (M : Model K X) (H : Frame M.T E) (hn : n ≠ 0) (x y z : X)
    (i j k : E) (r s t : ℝ) :
    deficit M H (insert n N) e x y z i j k r s t +
    deficit M H (insert (-n) N) e x y z i j k r s t = deficit M H N e x y z i j k r s t := by
  unfold deficit realThree
  rw [sub_add_sub_comm,split_probe N e M H hn,split_compare N e hn]

end BOne.Cell

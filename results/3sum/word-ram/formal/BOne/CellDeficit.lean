import BOne.CellRig

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Work with the full alternating sum through order two. It agrees
with the missed trial whenever the weighted threshold is nonnegative
and is an upper bound for the missed trial in every other case. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}

def compareAt (N : Finset E) (e i j k : E) (r s t : ℝ) :=
  Cell.trial N e i j k (Tilt.interior r s t) (Tilt.interior s t r) (Tilt.interior t r s)

def deficit (M : Model K X) (H : Frame M.T E) (N : Finset E) (e : E)
    (x y z : X) (i j k : E) (r s t : ℝ) :=
  realThree M.cat M.A H N e x y z i j k - compareAt N e i j k r s t

variable (d : Rig M H x y z r s t) (fl : Flat K)
  (N : Finset E) (e i j k : E)
include d

theorem Rig.comparison_nn : 0 ≤ compareAt N e i j k r s t := by
  obtain ⟨u,v,w,_,dg⟩ := d.vectors
  rw [compareAt,trial_eq]
  exact integral_nonneg fun _ => dg.nn ..

include fl
theorem Rig.drop_one :
    realThree M.cat M.A H N e x y z i j k ≤
      twoMiss N e j k (Tilt.interior r s t) := by
  have h := d.angle
  have ht := twoHit_mono N e j k (opp_range _).1 h (interior_range ..).2
  calc
    _ ≤ probe H M.A N e {H.place M.cat j y,H.place M.cat k z} :=
      j_mono M.A M.T M.disc (initial H _ _)
        (union_subset_union_right (subset_insert _ _)) _
    _ = _ := real_two fl N e j k d.hy d.hz d.ey d.ez
    _ ≤ _ := add_le_add_right ht _

theorem Rig.drop_two :
    realThree M.cat M.A H N e x y z i j k ≤ mass N e - oneHit N e i := by
  rw [←real_one fl N e i d.hx d.ex]
  exact j_mono M.A M.T M.disc (initial H _ _)
    (union_subset_union_right (singleton_subset_iff.mpr (mem_insert_self ..))) _

omit d fl [BorelSpace E] in
theorem deficit_cycle :
    deficit M H N e y z x j k i s t r = deficit M H N e x y z i j k r s t := by
  unfold deficit compareAt
  rw [real_cycle,trial_cycle]

theorem Rig.deficit_upper :
    deficit M H N e x y z i j k r s t ≤ mass N e-oneHit N e i :=
  (sub_le_self _ (d.comparison_nn N e i j k)).trans (d.drop_two fl N e i j k)

theorem Rig.deficit_lower :
    deficit M H N e x y z i j k r s t ≤ oneHit N e i -
      twoHit N e k i (Tilt.interior s t r) - twoHit N e i j (Tilt.interior t r s) := by
  have h := d.drop_one fl N e i j k
  unfold deficit compareAt Cell.trial
  unfold twoMiss at h
  linarith only [h]

omit d fl [BorelSpace E] in
theorem twoHit_nn (a : ℝ) : 0 ≤ twoHit N e i j a :=
  integral_nonneg fun _ => (two_bounds ..).1

theorem Rig.deficit_one :
    deficit M H N e x y z i j k r s t ≤ oneHit N e i :=
  (d.deficit_lower fl N e i j k).trans ((sub_le_self _ (twoHit_nn ..)).trans
    (sub_le_self _ (twoHit_nn ..)))

theorem Rig.deficit_mass :
    deficit M H N e x y z i j k r s t ≤ mass N e :=
  (d.deficit_upper fl N e i j k).trans (sub_le_self _ (integral_nonneg fun _ => (tail_bounds _).1))

end BOne.Cell

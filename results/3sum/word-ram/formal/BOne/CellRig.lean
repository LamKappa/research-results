import BOne.CellVoid
import BOne.TiltWeights
import BOne.CellNormalize

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Unit transverse data. The incidence equations of the three
angles follow from stationarity even in the collinear case. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}

structure Rig (M : Model K X) (H : Frame M.T E) (x y z : X) (r s t : ℝ) : Prop where
  hx : H.Vert x
  hy : H.Vert y
  hz : H.Vert z
  ex : M.T.normSq x=1
  ey : M.T.normSq y=1
  ez : M.T.normSq z=1
  hr : 0 < r
  hs : 0 < s
  ht : 0 < t
  sum : r+s+t=1
  stat : Median.stationary M.T r s t x y z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Rig.cycle (d : Rig M H x y z r s t) : Rig M H y z x s t r :=
  ⟨d.hy,d.hz,d.hx,d.ey,d.ez,d.ex,d.hs,d.ht,d.hr,by linarith only [d.sum],
    fun u => by linarith only [d.stat u]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Rig.vectors (d : Rig M H x y z r s t) :
    ∃ u v w : Plane, Data H x y z u v w r s t ∧
      Diagram u v w (Tilt.interior r s t) (Tilt.interior s t r) (Tilt.interior t r s) := by
  obtain ⟨u,v,w,hu,hv,hw,eq⟩ := Planar.balance d.hr d.hs d.ht d.stat
  exact ⟨u,v,w,⟨d.hx,d.hy,d.hz,hu,hv,hw,d.hr,d.hs,d.ht,d.stat,eq⟩,
    (from_vectors eq d.hr d.hs d.ht (hu.trans d.ex) (hv.trans d.ey) (hw.trans d.ez)).2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Rig.triangle (d : Rig M H x y z r s t) :
    Triangle (Tilt.interior r s t) (Tilt.interior s t r) (Tilt.interior t r s) r s t := by
  obtain ⟨_,_,_,D,_⟩ := d.vectors
  exact (from_vectors D.balance d.hr d.hs d.ht (D.hu.trans d.ex)
      (D.hv.trans d.ey) (D.hw.trans d.ez)).1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Rig.angle (d : Rig M H x y z r s t) :
    opposite (M.T.pairing y z) ≤ Tilt.interior r s t := by
  let f : Circle.Fan M.T := ⟨x,y,z,d.ex,d.ey,d.ez⟩
  exact arccos_le_arccos (f.order M.cat d.hr d.hs d.ht d.stat)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem actual {y z : X} (hy : T.normSq y=1) (hz : T.normSq z=1) :
    Match T y z fstAxis (dir (opposite (T.pairing y z))) := by
  have h := T.dist_sq y z
  rw [hy,hz] at h
  have hy' : dist T.vertex y=1 := (sq_eq_sq₀ dist_nonneg zero_le_one).mp (hy.trans (one_pow _).symm)
  have hz' : dist T.vertex z=1 := (sq_eq_sq₀ dist_nonneg zero_le_one).mp (hz.trans (one_pow _).symm)
  have hh := Axis.lower T y z
  rw [hy',hz'] at hh
  refine ⟨by rw [hy,unit0,one_pow],by rw [hz,unit,one_pow],?_⟩
  rw [pair_dot,opp_cos (by linarith only [hh]) (by linarith only [h,sq_nonneg (dist y z)])]

theorem real_two (fl : Flat K) (N : Finset E) (e i j : E)
    (hx : H.Vert x) (hy : H.Vert y) (ex : M.T.normSq x=1) (ey : M.T.normSq y=1) :
    probe H M.A N e {H.place M.cat i x,H.place M.cat j y} =
      twoMiss N e i j (opposite (M.T.pairing x y)) := by
  rw [pair_eval H M.cat fl M.disc M.hom _ _ _ _ hx hy (actual ex ey),
    flat_two _ _ _ _ unit0 (unit _) (pair_dot _)]

theorem real_one (fl : Flat K) (N : Finset E) (e i : E)
    (hx : H.Vert x) (ex : M.T.normSq x=1) :
    probe H M.A N e {H.place M.cat i x} = mass N e-oneHit N e i := by
  have h := real_two fl N e i i hx hx ex ex
  rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),M.T.pairing_self,ex,Tilt.opposite,
    arccos_neg_one,twoMiss,twoHit] at h
  simp only [pair_endpoint_pi] at h
  rw [h]
  unfold oneHit
  ring

end BOne.Cell

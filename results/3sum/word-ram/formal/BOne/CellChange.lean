import BOne.CellBand
import BOne.AxisNested

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Quantitative comparison of the true readings under a tightening
of all three tests. Only scalar one-mark probabilities enter. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Frame.shift_move (M : Model K X) (H : Frame M.T E) (w i : E) (x : X)
    {u v : ℝ} (h : 0 ≤ u+v) :
    slide M.T M.cat (H.place M.cat (Gauss.push w i (-v)) x)
      (H.emb (-w)) ((u+v)*√(dim E)) =
      H.place M.cat (Gauss.push w i u) x := by
  rw [slide,←H.smul (mul_nonneg h (sqrt_nonneg _))]
  change H.place M.cat _ (H.place M.cat _ x) = _
  rw [H.compose]
  congr 1
  unfold Gauss.push
  rw [add_left_comm,←add_smul,←add_mul,show u+v+-v=u by ring]

theorem single_change (fl : Flat K) (N : Finset E) (e w i : E) (U : Finset X)
    (he : -e ∈ N) (hw : -w ∈ N) (hx : H.Vert x) (ex : M.T.normSq x=1)
    {u : ℝ} (hu : 0 ≤ u) :
    probe H M.A N e (insert (H.place M.cat i x) U) -
    probe H M.A N e (insert (H.place M.cat (Gauss.push w i (-u)) x) U) ≤
    oneHit N e (Gauss.push w i (-u)) - oneHit N e i := by
  let q := Gauss.push w i (-u)
  have h : Generated M.T M.cat (insert (H.place M.cat q x) (base H N)) (H.place M.cat i x) := by
    have eq := Frame.shift_move M H w i x (u:=0) (v:=u) (by simpa)
    rw [push_zero] at eq
    rw [←eq]
    exact .add (.scale (by positivity) (.base (mem_insert_of_mem
      (mem_insert_of_mem (mem_image_of_mem _ hw))))) (.base (mem_insert_self ..))
  have h1 := Axis.single_loss M.cat M.A M.hom M.disc (H.neg e) (mem_insert_self ..)
    (mem_insert_of_mem (mem_image_of_mem _ he)) (subset_union_left (s₂:=U)) h
  have h2 := real_one fl N e i hx ex
  have h3 := real_one fl N e q hx ex
  simp only [probe,base,union_insert,union_singleton] at h2 h3 ⊢
  rw [h2,h3] at h1
  unfold q at h1
  linarith only [h1]

theorem Rig.change (d : Rig M H x y z r s t) (fl : Flat K)
    (N : Finset E) (e w i j k : E) (he : -e ∈ N) (hw : -w ∈ N)
    {u : ℝ} (hu : 0 ≤ u) :
    let f := fun i => Gauss.push w i (-u)
    let h := fun i => oneHit N e (f i) - oneHit N e i
    realThree M.cat M.A H N e x y z i j k -
      realThree M.cat M.A H N e x y z (f i) (f j) (f k) ≤ h i+h j+h k := by
  let f := fun i => Gauss.push w i (-u)
  have h1 := single_change fl N e w i {H.place M.cat j y,H.place M.cat k z} he hw d.hx d.ex hu
  have h2 := single_change fl N e w j {H.place M.cat k z,H.place M.cat (f i) x} he hw d.hy d.ey hu
  have h3 := single_change fl N e w k {H.place M.cat (f i) x,H.place M.cat (f j) y} he hw d.hz d.ez hu
  change realThree _ _ _ _ _ y z x j k (f i) - realThree _ _ _ _ _ y z x (f j) k (f i) ≤ _ at h2
  change realThree _ _ _ _ _ z x y k (f i) (f j) - realThree _ _ _ _ _ z x y (f k) (f i) (f j) ≤ _ at h3
  rw [real_cycle,real_cycle _ _ _ _ _ x y z _ (f j) k] at h2
  rw [real_cycle,real_cycle _ _ _ _ _ y z x _ (f k) (f i),
    real_cycle,real_cycle _ _ _ _ _ x y z _ (f j) (f k)] at h3
  dsimp only [realThree,f] at h2 h3 ⊢
  linarith only [h1,h2,h3]

end BOne.Cell

import BOne.CellSplit
import BOne.LineSeed
import BOne.AxisFree

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! The horizontal projection of the three marks is a free insertion
at the true stationary weights. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}
open Geom
def bary (i j k : E) (r s t : ℝ) := r • i+s • j+t • k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem score_bary (i j k g : E) (r s t : ℝ) :
    score (bary i j k r s t) g = r*score i g+s*score j g+t*score k g := by
  simp only [score,bary,inner_add_right,real_inner_smul_right]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bary_pair (M : Model K X) (H : Frame M.T E) (i j k : E) (r s t : ℝ) (p : X) :
    M.T.pairing (H.emb (bary i j k r s t)) p =
    r*M.T.pairing (H.emb i) p + s*M.T.pairing (H.emb j) p + t*M.T.pairing (H.emb k) p := by
  rw [bary,H.add M.cat,(H.pure _).dot M.cat,H.add M.cat,
    (H.pure _).dot M.cat,H.smul_pair,H.smul_pair,H.smul_pair]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Rig.quadratic (d : Rig M H x y z r s t) (i j k : E) (p : X) :
    let F := energy r s t (H.place M.cat i x) (H.place M.cat j y) (H.place M.cat k z)
    let m := H.emb (bary i j k r s t)
    F m + dist m p^2 ≤ F p := by
  let m := H.emb (bary i j k r s t)
  have h (q : X) :
      energy r s t (H.place M.cat i x) (H.place M.cat j y) (H.place M.cat k z) q =
        M.T.normSq q + r * M.T.normSq (H.place M.cat i x) +
         s * M.T.normSq (H.place M.cat j y)+t*M.T.normSq (H.place M.cat k z)
          - 2*M.T.pairing m q -
          2*(r*M.T.pairing x q+s*M.T.pairing y q+t*M.T.pairing z q) := by
    unfold energy
    rw [dist_comm q,dist_comm q,dist_comm q,M.T.dist_sq,M.T.dist_sq,M.T.dist_sq]
    simp only [m,bary_pair M H,Frame.place,Horizontal.dot M.cat (H.pure _)]
    linarith only [congrArg (· * M.T.normSq q) d.sum]
  have he (y : X) (hy : H.Vert y) : M.T.pairing y m = 0 := by rw [M.T.pairing_comm,hy]
  change energy _ _ _ _ _ _ m + dist m p^2 ≤ _
  rw [h m,h p,he x d.hx,he y d.hy,he z d.hz,M.T.pairing_self,M.T.dist_sq]
  linarith only [d.stat p]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Rig.anchored [CompleteSpace X] (d : Rig M H x y z r s t) (N : Finset E)
    (e i j k : E) :
    realThree M.cat M.A H (insert (bary i j k r s t) N) e x y z i j k =
      realThree M.cat M.A H N e x y z i j k := by
  let m := H.emb (bary i j k r s t)
  let S : Finset X := {H.place M.cat i x,H.place M.cat j y,H.place M.cat k z}
  have h : Diagonal.cost M.A (insert m (base H N ∪ S)) =
      Diagonal.cost M.A (base H N ∪ S) := by
    apply Line.base_center M.cat m M.A M.disc (x:=H.place M.cat i x)
      (y:=H.place M.cat j y) (z:=H.place M.cat k z)
      (mem_union_right _ (mem_insert_self ..))
      (mem_union_right _ (mem_insert_of_mem (mem_insert_self ..)))
      (mem_union_right _ (by simp)) d.hr d.hs d.ht
    intro p
    rcases eq_or_ne m p with h|h
    · exact Or.inr h
    exact Or.inl (lt_of_lt_of_le (lt_add_of_pos_right _
      (pow_pos (dist_pos.mpr h) 2)) (d.quadratic i j k p))
  have q := j_free M.A M.disc M.hom (initial H N S) h (H.emb e)
  simp only [base,m,S,realThree,probe,image_insert,insert_union,insert_comm M.T.vertex] at q ⊢
  exact q

theorem Rig.mass_bound [CompleteSpace X] (d : Rig M H x y z r s t) (fl : Flat K)
    (N : Finset E) (e i j k : E) :
    realThree M.cat M.A H N e x y z i j k ≤ mass (insert (bary i j k r s t) N) e := by
  rw [←d.anchored N e i j k]
  exact max_probe fl M H _ _ _

end BOne.Cell

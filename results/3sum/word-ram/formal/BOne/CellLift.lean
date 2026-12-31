import BOne.CellThree
import BOne.AxisTransfer
import BOne.LineEstimate

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Transport of the old horizontal frame into a displaced tangent
cone. Orthogonality follows by testing balance in the two transported
horizontal directions. -/
open TangentCone Planar Geom
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable (H : Frame T E) (h : CATZero X) {p x y z : X} {a b c : ℝ}

def Frame.lift (p : X) : Frame (coneData h p) E where
  emb i := send T h p (H.emb i)
  pair i j := ((H.pure i).send_exact h p _).trans (H.pair i j)
  neg i q := by
    rw [(H.pure i).transport h p,(H.pure (-i)).transport h p]
    exact (Horizontal.line h p (H.neg i)).all h q

theorem Frame.lift_zero (hx : H.Vert x) :
    (H.lift h p).Vert (send T h p x) :=
  fun i => ((H.pure i).send_exact h p x).trans (hx i)

theorem Frame.lift_place (p : X) (i : E) (x : X) :
    send T h p (H.place h i x) =
      (H.lift h p).place (tangentCAT h p) i (send T h p x) :=
  (H.pure i).send_add h p x

theorem Frame.perp (hd : 0 < dist T.vertex p)
    (hx : H.Vert x) (hy : H.Vert y) (hz : H.Vert z)
    (hp : 0 < a+b+c)
    (hs : Median.stationary (coneData h p) a b c (log h p x) (log h p y) (log h p z)) :
    (H.lift h p).Vert (Line.axial h hd).up := by
  let B := Line.axial h hd
  let G := H.lift h p
  have hu (i : E) : 0 ≤ (coneData h p).pairing (G.emb i) B.up := by
    have ht := hs (G.emb i)
    have he (v : X) (hv : H.Vert v) :
        (coneData h p).pairing (log h p v) (G.emb i) =
         -dist T.vertex p * (coneData h p).pairing (G.emb i) B.up := by
      rw [Line.undo h hd,ConeData.pairing_comm _ (send T h p v),H.lift_zero h hv i]
      rw [Line.Basis.coord,ConeData.pairing_comm _ (Line.axial h hd).up]
      ring
    rw [he x hx,he y hy,he z hz] at ht
    apply nonneg_of_mul_nonneg_right _ (mul_pos hp hd)
    linarith only [ht]
  intro i
  exact le_antisymm (by linarith only [G.neg i B.up,hu (-i)]) (hu i)

theorem Frame.lift_slope {A : Prices.Atlas K X} {B : Prices.Atlas K (TangentCone h p)}
    (limit : Tangent h p A B) (disc : Disciplined A) (disc' : Disciplined B)
    (hom : Homogeneous T A) (N : Finset E) (e i j k : E) (x y z : X) :
    realThree h A H N e x y z i j k ≤ realThree (tangentCAT h p) B (H.lift h p) N e
      (send T h p x) (send T h p y) (send T h p z) i j k := by
  have hh := limit.slope disc disc' hom (initial H N {H.place h i x,H.place h j y,H.place h k z})
    (H.pure e)
  simp only [Cell.base,image_union,image_insert,image_singleton,image_image,Axis.base,
    H.lift_place h p] at hh
  exact hh

end BOne.Cell

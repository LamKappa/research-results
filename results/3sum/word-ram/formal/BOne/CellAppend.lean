import BOne.CellLift
import BOne.GaussAxis

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Turn one more horizontal basis direction into an explicit
Gaussian coordinate, without changing the actual reading. -/
open Gauss
open TangentCone Planar Geom
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable (H : Frame T E) (h : CATZero X) {p x y z : X} {a b c : ℝ}
variable (B : Line.Basis T) (hb : H.Vert B.up)

include hb in
theorem Frame.orth (i : E) (s : ℝ) :
    T.pairing (H.emb i) (B.vector s)=0 := by
  rw [T.pairing_comm,B.signed,Line.Basis.coord,T.pairing_comm,hb,mul_zero]

def Frame.append (hb : H.Vert B.up) : Frame T (Aug E) where
  emb x := T.add h (H.emb x.fst) (B.vector x.snd)
  neg i z := by
    rw [(H.pure _).dot h,(H.pure _).dot h]
    change T.pairing (H.emb i.fst) z + T.pairing (B.vector i.snd) z +
      (T.pairing (H.emb (-i.fst)) z+T.pairing (B.vector (-i.snd)) z)=0
    linarith only [H.neg i.fst z,B.neg i.snd z]
  pair i j := by
    rw [(H.pure _).dot h,(H.pure _).linear h,(B.horizontal _).linear h,H.pair,
      B.pair,T.pairing_comm (B.vector _) (H.emb _),H.orth B hb,H.orth B hb,zero_add,add_zero]
    exact (extend_dot i.fst j.fst i.snd j.snd).symm

theorem Frame.ground (i : E) : (H.append h B hb).emb (Gauss.ground i) = H.emb i := by
  change T.add h (H.emb i) (B.vector 0)=_
  rw [B.zero,T.add_vertex]

theorem Frame.extend_place (i : E) (x : X) :
    (H.append h B hb).place h (Gauss.extend i (B.coord x)) (B.rest h x) = H.place h i x := by
  change T.add h (T.add h (H.emb i) (B.vector (B.coord x))) (B.rest h x) = _
  rw [←(H.pure i).assoc h (B.horizontal _),←show B.atPoint h (B.coord x) (B.rest h x) =
      T.add h (B.vector (B.coord x)) (B.rest h x) from rfl,B.recover]
  rfl

theorem Frame.extend_vert (hx : H.Vert x) :
    (H.append h B hb).Vert (B.rest h x) := by
  intro i
  change T.pairing (T.add h (H.emb i.fst) (B.vector i.snd)) (B.rest h x)=_
  rw [(H.pure _).dot h,B.signed,B.rest_orthogonal,mul_zero,add_zero,T.pairing_comm,
    B.rest_dot,T.pairing_comm,hx,show B.coord (H.emb i.fst)=0 by rw [Line.Basis.coord,T.pairing_comm,hb]]
  ring

theorem Frame.extend_real (A : Prices.Atlas K X) (N : Finset E) (e i j k : E) (x y z : X) :
    realThree h A (H.append h B hb) (wall N) (Gauss.ground e) (B.rest h x) (B.rest h y) (B.rest h z)
      (Gauss.extend i (B.coord x)) (Gauss.extend j (B.coord y)) (Gauss.extend k (B.coord z)) =
    realThree h A H N e x y z i j k := by
  have he : (H.append h B hb).emb ∘ (Gauss.ground : E → Aug E) = H.emb :=
    funext (H.ground h B hb)
  simp only [realThree,H.extend_place h B hb,probe,H.ground h B hb,wall,base,image_image,he]

end BOne.Cell

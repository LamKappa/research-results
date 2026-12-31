import BOne.PlanarMetric
import BOne.LineMotion

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! A horizontal Euclidean factor, specified intrinsically by all
its pairings. The configuration is not assumed to span the cone. -/
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}

structure Frame (T : ConeData X) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  emb : E → X
  neg : ∀ v x, T.pairing (emb v) x+T.pairing (emb (-v)) x=0
  pair : ∀ u v, T.pairing (emb u) (emb v) = ⟪u,v⟫

namespace Frame
variable (H : Frame T E) (h : CATZero X)

def place (u : E) (x : X) := T.add h (H.emb u) x
def Vert (x : X) := ∀ u, T.pairing (H.emb u) x=0

theorem pure (v : E) : Horizontal T (H.emb v) := ⟨_,H.neg v⟩
theorem sq (v : E) : T.normSq (H.emb v) = ‖v‖^2 := by
  rw [←T.pairing_self,H.pair,real_inner_self_eq_norm_sq]
theorem len (v : E) : dist T.vertex (H.emb v)=‖v‖ :=
  (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp (H.sq v)

theorem zero : H.emb 0=T.vertex := by
  symm;exact dist_eq_zero.mp ((H.len _).trans norm_zero)

theorem iso : Isometry H.emb := by
  apply Isometry.of_dist_eq
  intro u v
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [T.dist_sq,H.sq,H.sq,H.pair,dist_eq_norm,norm_sub_sq_real]
  ring

theorem add (u v : E) : H.emb (u+v) = T.add h (H.emb u) (H.emb v) := by
  apply Axis.test T
  rw [H.sq,T.normSq_add,H.sq,H.sq,H.pair,norm_add_sq_real,T.pairing_comm,
    (H.pure _).dot h,H.pair,H.pair,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm v u]
  exact le_of_eq (by ring)

theorem smul {r : ℝ} (hr : 0 ≤ r) (u : E) : H.emb (r • u) = T.scale r (H.emb u) := by
  apply Axis.test T
  rw [H.sq,T.normSq_scale hr,H.sq,T.pairing_scale_right hr,H.pair,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hr,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact le_of_eq (by ring)

theorem smul_pair {r : ℝ} (u : E) (x : X) :
    T.pairing (H.emb (r • u)) x = r*T.pairing (H.emb u) x := by
  rcases le_total 0 r with hr|hr
  · rw [H.smul hr,T.pairing_scale_left hr]
  rw [show r • u = -((-r) • u) by simp]
  have e := H.neg ((-r) • u) x
  rw [H.smul (neg_nonneg.mpr hr),T.pairing_scale_left (neg_nonneg.mpr hr)] at e
  linarith only [e]

theorem origin (x : X) : H.place h 0 x=x := by
  rw [place,H.zero,T.add_comm,T.add_vertex]

theorem scale (u : E) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    T.scale r (H.place h u x) = H.place h (r • u) (T.scale r x) := by
  rw [place,(H.pure _).scale_add h _ hr,place,H.smul hr]

theorem compose (u v : E) (x : X) :
    H.place h u (H.place h v x)=H.place h (u+v) x := by
  rw [place,place,(H.pure _).assoc h (H.pure _),place,H.add h]

theorem at_vertex (u : E) : H.place h u T.vertex = H.emb u := T.add_vertex h _

theorem linear (u v : E) (x : X) :
    T.pairing (H.emb u) (H.place h v x) = ⟪u,v⟫+T.pairing (H.emb u) x := by
  rw [place,(H.pure _).linear h,H.pair]

theorem distance (u v : E) {x y : X} (hx : H.Vert x) (hy : H.Vert y) :
    dist (H.place h u x) (H.place h v y)^2 = dist u v^2 + dist x y^2 := by
  rw [T.dist_sq,place,place,T.normSq_add,T.normSq_add,
    (H.pure _).dot h,(H.pure _).linear h,T.pairing_comm x (T.add h _ _),
    (H.pure _).dot h,H.pair,H.sq,H.sq,hx,hy,hx,hy,T.pairing_comm y x,
    dist_eq_norm u v,norm_sub_sq_real,T.dist_sq x y]
  ring

end Frame

def line (E : Line.Basis T) : Frame T ℝ where
  emb := E.vector
  neg := E.neg
  pair u v := (E.pair _ _).trans (by simp [mul_comm])

end BOne.Cell

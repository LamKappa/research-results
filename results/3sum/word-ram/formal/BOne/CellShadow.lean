import BOne.CellNormalize

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Planar

theorem line_vert {X : Type} [MetricSpace X] {T : ConeData X}
    (E : Line.Basis T) {x : X} (h : E.coord x=0) : (line E).Vert x := by
  intro r
  exact (E.signed _ _).trans (by rw [h,mul_zero])

theorem Comparison.shadow {K : Type} [Field K] (comp : Comparison K) (fl : Flat K) :
    Shadow K := by
  intro X _ _ M E x y z u v w a b c hx hy hz hu hv hw ha hb hc hq he i j k e he'
  have D : Data (line E) x y z u v w a b c :=
    ⟨line_vert E hx,line_vert E hy,line_vert E hz,hu,hv,hw,ha,hb,hc,hq,he⟩
  have h := normalize (M:=M) comp fl D ∅ e (by rw [Real.norm_eq_abs,he']) i j k
  unfold realThree flatThree probe flatProbe at h
  have ec : (base (line E) ∅ ∪ {(line E).place M.cat i x,
      (line E).place M.cat j y,(line E).place M.cat k z}) =
      {M.T.vertex,E.atPoint M.cat i x,E.atPoint M.cat j y,E.atPoint M.cat k z} := by
    simp only [base,image_empty,insert_union,empty_union]
    rfl
  have ef : (bare ∅ ∪ {Planar.join i u,Planar.join j v,Planar.join k w}) =
      Planar.trace (Planar.join i u) (Planar.join j v) (Planar.join k w) := by
    ext p
    simp [bare,Planar.trace]
    tauto
  rw [ec,ef] at h
  exact h

end BOne.Cell

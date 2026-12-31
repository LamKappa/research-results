import BOne.PlanarShadow

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 860000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Planar
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Line Filter WithLp

open Finset BOne.Circle
theorem swapdrop {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Finset E) (v : E) {d : ℝ} (hd : 0 ≤ d) :
    Width.shade (insert 0 (insert (-(d • v)) S)) v = Width.shade (insert 0 S) v := by
  rw [insert_comm,Width.drop _ _ hd]

variable {X K : Type} [MetricSpace X] [Field K] [CompleteSpace X]
  (M : Model K X) (E : Basis M.T) (f : Fan M.T)
  {a b c r s t : ℝ} {u v w : Plane}

def chart (r s t : ℝ) (u v w : Plane) :=
  trace (r • join (E.coord f.x) u) (s • join (E.coord f.y) v)
    (t • join (E.coord f.z) w)
def actual (r s t : ℝ) :=
  ({M.T.vertex,M.T.scale r f.x,M.T.scale s f.y,M.T.scale t f.z} : Finset X)

omit [CompleteSpace X] in
theorem chart_zero (r s t : ℝ) (u v w : Plane) : 0 ∈ chart M E f r s t u v w :=
  mem_insert_self ..
omit [CompleteSpace X] in
theorem actual_zero (r s t : ℝ) : M.T.vertex ∈ actual M f r s t := mem_insert_self ..

omit [CompleteSpace X] in
theorem delete (r s t e d : ℝ) (u v w : Plane) (hd : 0 ≤ d) :
    Width.shade (Width.past (chart M E f r s t u v w) d (join e 0)) (join e 0) =
    Width.shade (trace (join (e*(-d)+r*E.coord f.x) (r • u))
      (join (e*(-d)+s*E.coord f.y) (s • v)) (join (e*(-d)+t*E.coord f.z) (t • w))) (join e 0) := by
  simp only [Width.past,chart,trace,image_insert,image_singleton,zero_add,place]
  rw [swapdrop _ _ hd]
  congr 1
  ext q
  simp

theorem compare_side (H : Shadow K)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : ‖u‖^2=M.T.normSq (E.rest M.cat f.x))
    (hv : ‖v‖^2=M.T.normSq (E.rest M.cat f.y))
    (hw : ‖w‖^2=M.T.normSq (E.rest M.cat f.z))
    (stat : Median.stationary M.T a b c (E.rest M.cat f.x)
      (E.rest M.cat f.y) (E.rest M.cat f.z)) (sum : a • u+b • v+c • w=0)
    (B : Basis M.T) {e : ℝ} (he : |e|=1)
    (se : ∀ d, B.vector d=E.vector (e*d))
    (d : ℝ) (hd : 0 ≤ d) :
    J M.A M.T (B.trail M.cat (actual M f r s t) d) B.up ≤
      Width.shade (Width.past (chart M E f r s t u v w) d (join e 0)) (join e 0) := by
  have eq : B.up=E.vector e := B.one.symm.trans ((se 1).trans (by rw [mul_one]))
  have eh (x) : B.atPoint M.cat (-d) x = E.atPoint M.cat (e*(-d)) x := by
    rw [Basis.atPoint,se,Basis.atPoint]
  have e1 := H M E _ _ _ _ _ _ _ _ _ (off E f.x M.cat hr) (off E f.y M.cat hs)
    (off E f.z M.cat ht) (scale_norm M.T hr hu) (scale_norm M.T hs hv)
    (scale_norm M.T ht hw) (div_pos ha hr) (div_pos hb hs) (div_pos hc ht)
    (scale_balance hr hs ht stat) (scale_sum hr hs ht sum)
    (e*(-d)+r*E.coord f.x) (e*(-d)+s*E.coord f.y) (e*(-d)+t*E.coord f.z) e he
  rw [eq,delete M E f _ _ _ _ _ _ _ _ hd]
  apply le_trans _ e1
  refine j_mono M.A M.T M.disc (mem_insert_self ..) ?_ _
  simp only [Basis.trail,actual,image_insert,image_singleton,eh,
    project E M.cat f.x hr,project E M.cat f.y hs,project E M.cat f.z ht]
  exact insert_subset_insert _ (subset_insert _ _)

end BOne.Planar

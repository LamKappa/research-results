import BOne.MedianBoundary
import BOne.MedianStationary
import BOne.MedianHull

/-!
The route from a three-ray comparison to the rectangular bound.
The auxiliary point, the price on the tangent, and all three rays
belong to a single placement. Nothing is assumed for a zero arm.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 620000
namespace BOne
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent
open Word3 Word3.Geom Median
open scoped Classical

def Tripod (F : Type) [Field F] : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompleteSpace X], CATZero X →
  ∀ (T : ConeData X) (A : Prices.Atlas F X) (x y z : X),
  T.normSq x = 1 → T.normSq y = 1 → T.normSq z = 1 →
  ∀ a b : ℝ, 0 < b → b ≤ a → a^2 < 2*b^2 → stationary T a b b x y z →
  ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
    half a b r s t ≤ Diagonal.cost A {T.vertex,T.scale r x,T.scale s y,T.scale t z}

variable {F X : Type} [Field F] [MetricSpace X]

theorem Median.rooted (A : Prices.Atlas F X) (h : CATZero X) (o x y z : X) :
    ∃ B : Prices.Atlas F (TangentCone h o),
      Diagonal.cost B {(TangentCone.coneData h o).vertex, TangentCone.log h o x,
          TangentCone.log h o y,TangentCone.log h o z} ≤
        Diagonal.cost A {o,x,y,z} := by
  obtain ⟨B,hB⟩ := tangent_atlas A h o
  have h0 : TangentCone.log h o o = (TangentCone.coneData h o).vertex := by
    symm
    exact dist_eq_zero.mp ((TangentCone.dist_vertex_log h o o).trans (dist_self _))
  have k := hB ![o,x,y,z]
  rw [←Diagonal.diagonal,←Diagonal.diagonal A] at k
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide] at k
  simp only [Finset.image_insert,Finset.image_singleton,Function.comp_apply] at k
  change Diagonal.cost B {TangentCone.log h o o,TangentCone.log h o x,
    TangentCone.log h o y,TangentCone.log h o z} ≤ Diagonal.cost A {o,x,y,z} at k
  rw [h0] at k
  exact ⟨B,k⟩

theorem Tripod.center (q : Tripod F) : CenterBound F := by
  intro Y _ _ h A v hv a b hb hle hac
  have ha := hb.trans_le hle
  obtain ⟨P,hP⟩ := prices F A
  obtain ⟨o,ho,hm⟩ := Median.marked h P v hb hle
  refine ⟨o,?_⟩
  by_contra! hbad
  obtain ⟨hr,hs,ht⟩ := interior h v (distances A v hv) ha hb hac o hm hbad
  rw [hP,cost_triple A v] at ho
  obtain ⟨B,hB⟩ := rooted A h o (v 0) (v 1) (v 2)
  have hd := q (tangentCAT h o) (TangentCone.coneData h o) B _ _ _
    (Median.unit h o (v 0) hr) (Median.unit h o (v 1) hs) (Median.unit h o (v 2) ht)
    a b hb hle hac (stationary_unit h v o ha hb hr hs ht hm) _ _ _ hr hs ht
  rw [recover h o _ hr,recover h o _ hs,recover h o _ ht] at hd
  have hu := hd.trans (hB.trans (ho.trans hv))
  exact hbad.not_ge ((disk ha hb hac _ _ _).trans
    (mul_le_of_le_one_right (diameter_pos hb hac).le hu))

end BOne

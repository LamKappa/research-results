import BOne.Sharp
import BOne.TripodRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

variable {K X : Type} [Field K] [Infinite K] [MetricSpace X]

theorem earned (T : ConeData X) (A : Prices.Atlas K X) (hom : Homogeneous T A) :
    Gains T A := gain_law T A hom (prices K A)

theorem realize_model (T : ConeData X) (h : CATZero X) (A : Prices.Atlas K X) :
    ∃ M : Model K X, M.T = T ∧ ∀ S, Diagonal.cost M.A S ≤ Diagonal.cost A S := by
  obtain ⟨B,hom,hb⟩ := homogenize T A
  exact ⟨⟨T,h,B,hom,prices K B,earned T B hom⟩,rfl,costs hb⟩

theorem cone (q : Sharp K) : Tripod K := by
  intro Y _ _ h T A x y z hx hy hz a b hb ha hac hs r s t hr ht hu
  obtain ⟨M,rfl,hm⟩ := realize_model T h A
  exact (q M x y z hx hy hz a b hb ha hac hs r s t hr ht hu).trans (hm _)

theorem complete (q : Sharp ℚ) : ThreeList ∧ SingleList ∧ NativeSingle :=
  Tripod.complete (cone q)

end BOne.Radial

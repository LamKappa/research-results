import BOne.ConeThreshold
import BOne.ConeHomogeneous

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! An explicit finite-list version of the reciprocal-gain comparison.
It includes the joint inverse pivot and the zero-gain convention. -/
variable {K X : Type} [Field K] [MetricSpace X] (T : ConeData X) (A : Prices.Atlas K X)

def Gains : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : X) (y : I → X), dist T.vertex x=1 →
  ∀ a b : I → ℝ, Press.Pos a → Press.Pos b → ∀ p q v : ℝ, 0 < p → 0 < q →
    v ∈ Set.Icc (0:ℝ) 1 →
    let L := profit T A x y a p
    let R := profit T A x y b q
    let V := profit T A x y (Filtration.blend a b v) (Gain.mix p q v)
    min L R ≤ V ∧ (0 < L → 0 < R → 0 < V ∧ V⁻¹ ≤ Gain.mix L⁻¹ R⁻¹ v)

theorem gain_law [Infinite K] (hom : Homogeneous T A) (disc : Disciplined A) :
    Gains T A := by
  intro I _ _ x y hx a b ha hb p q v hp hq hv
  exact ⟨quasi T A x y hom disc hx ha hb hv hp hq,
    convex_gain T A x y hom disc hx ha hb hv hp hq⟩

theorem costs {A B : Prices.Atlas K X}
    (h : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
        (x : I → X) (U : Tensor K I), B.price x U ≤ A.price x U)
    (S : Finset X) : Diagonal.cost B S ≤ Diagonal.cost A S := by
  unfold Diagonal.cost
  split
  · rename_i hS
    let _ : Nonempty S := hS.to_subtype
    exact h _ _
  exact le_rfl

end BOne.Radial

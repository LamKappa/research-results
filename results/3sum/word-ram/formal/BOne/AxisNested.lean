import BOne.AxisCellGain
import BOne.AxisFree

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Slope loss is submodular in the presence of the negative bias.
A change to a stricter mark costs at most its one-mark loss. -/
variable {X K : Type} [MetricSpace X] [Field K]
  {T : ConeData X} (h : CATZero X) (A : Prices.Atlas K X)
  {S U : Finset X} {x y : X}

include h in
theorem gain_decreases (hom : Homogeneous T A) (disc : Disciplined A)
    (he : ∀ z, T.pairing x z+T.pairing y z=0) (hs : T.vertex ∈ S)
    (hy : y ∈ S) (hu : S ⊆ U) (z : X) :
    charge_gain T A U x z ≤ charge_gain T A S x z := by
  apply le_of_tendsto_of_tendsto
    (gain_limit h A hom disc he (hu hs) (hu hy) z)
    (gain_limit h A hom disc he hs hy z)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  apply div_le_div_of_nonneg_right _ (pow_nonneg ht'.le 3)
  exact dec A disc (insert_nonempty ..) (insert_subset_insert _ (insert_subset_insert _ hu)) _

theorem single_loss (hom : Homogeneous T A) (disc : Disciplined A)
    (he : ∀ z, T.pairing x z+T.pairing y z=0) (hs : T.vertex ∈ S)
    (hy : y ∈ S) (hu : S ⊆ U) {i j : X} (gen : Generated T h (insert j S) i) :
    J A T (insert i U) x - J A T (insert j U) x ≤
    J A T (insert i S) x - J A T (insert j S) x := by
  have h1 := gain_decreases h A hom disc he (mem_insert_of_mem (b:=i) hs)
    (mem_insert_of_mem hy) (insert_subset_insert i hu) j
  have h2 := gen.free h A disc hom (mem_insert_of_mem hs) x _ (insert_subset_insert j hu)
  have h3 := gen.free h A disc hom (mem_insert_of_mem hs) x _ Subset.rfl
  rwa [charge_gain,charge_gain,insert_comm j i,insert_comm j i,h2,h3] at h1

end BOne.Axis

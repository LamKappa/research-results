import BOne.CellIsometry
import BOne.WidthBase
import BOne.AxisDerivative

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! The Euclidean restriction interface. Only the diagonal on a
finite subset of an isometrically embedded convex set is used. -/
open Planar
def Flat (K : Type) [Field K] :=
  ∀ {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MetricSpace X]
    (A : Prices.Atlas K X), Disciplined A →
    ∀ (C : Set E), Convex ℝ C → ∀ (φ : E → X),
      (∀ x ∈ C, ∀ y ∈ C, dist (φ x) (φ y) = dist x y) →
      ∀ S : Finset E, S.Nonempty → (S : Set E) ⊆ C →
        Diagonal.cost A (S.image φ) = Width.price S

variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h : CATZero X} {A : Prices.Atlas K X} {x y : X} {p q : Plane}
  {H : Frame T E}

theorem patch_price (fl : Flat K) (disc : Disciplined A)
    (R : Realization T h x y p q) (hx : H.Vert x) (hy : H.Vert y) (fit : Match T x y p q)
    {S : Finset (Planar.Product E)} (hn : S.Nonempty) (hs : (S : Set _) ⊆ patch E p q) :
    Diagonal.cost A (S.image (R.map H)) = Width.price S :=
  fl A disc _ patch_convex (R.map H) (fun _ hu _ hv => R.iso hx hy fit hu hv) S hn hs

theorem patch_J (fl : Flat K) (disc : Disciplined A) (hom : Homogeneous T A)
    (R : Realization T h x y p q) (hx : H.Vert x) (hy : H.Vert y) (fit : Match T x y p q)
    {S : Finset (Planar.Product E)} (h0 : 0 ∈ S) (hs : (S : Set _) ⊆ patch E p q)
    (e : E) :
    J A T (S.image (R.map H)) (H.emb e) = Width.shade S (join e 0) := by
  have hl : T.vertex ∈ S.image (R.map H) := mem_image.mpr ⟨_,h0,R.apex H⟩
  have hd := Axis.derivative A T hom disc hl (H.emb e)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
    (Width.derivative h0 (join e 0))
  apply tendsto_nhds_unique_of_eventuallyEq hd ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have hjoin : join e 0 ∈ patch E p q := wedge_zero
  have ha : ((↑(insert (r • join e 0) S : Finset _) : Set _) ⊆ patch E p q) := by
    rw [coe_insert,Set.insert_subset_iff]
    exact ⟨patch_scale hjoin hr.le,hs⟩
  have h1 := patch_price fl disc R hx hy fit (insert_nonempty _ _) ha
  rw [image_insert,R.hom hx hy fit hjoin hr.le,R.horizon] at h1
  have h2 := patch_price fl disc R hx hy fit ⟨0,h0⟩ hs
  simp only [inc,h1,h2,slope_def_field,zero_smul,sub_zero]
  congr 3 <;> (ext u; simp [h0])

end BOne.Cell

import BOne.CellScale

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Planar OAI.LinearAlgebra.SpectralBooks
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] {r s t : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem joined_scale (r : ℝ) (i : E) (u : Plane) :
    Planar.join (r • i) (r • u) = r • Planar.join i u := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem negative (x y : E) (hr : 0 < r) : ⟪x,r • y⟫ ≤ 0 ↔ ⟪x,y⟫ ≤ 0 := by
  rw [real_inner_smul_right]
  simpa only [mul_zero] using (mul_le_mul_iff_right₀ hr (b:=⟪x,y⟫) (c:=0))

theorem flat_scale (N : Finset E) (e : E) (u v w : Plane) (i j k : E)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    flatThree N e (r • u) (s • v) (t • w) (r • i) (s • j) (t • k) =
      flatThree N e u v w i j k := by
  rw [flatThree,flatThree,flatProbe,flatProbe,joined_scale,joined_scale,joined_scale]
  unfold Width.shade
  have h : normalConeAtZero
      (bare N ∪ {r • Planar.join i u,s • Planar.join j v,t • Planar.join k w}) =
      normalConeAtZero (bare N ∪ {Planar.join i u,Planar.join j v,Planar.join k w}) := by
    ext x
    simp only [normalConeAtZero,Set.mem_ofPred,Finset.forall_mem_union,
      Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,negative _ _ hr,negative _ _ hs,
      negative _ _ ht]
  rw [h]

end BOne.Cell

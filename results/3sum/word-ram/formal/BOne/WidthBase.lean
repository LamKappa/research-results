import OAI.LinearAlgebra.SpectralBooks.TriangleWidth

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 840000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Width
open OAI.LinearAlgebra.SpectralBooks Filter MeasureTheory ProbabilityTheory Finset

/-! Gaussian mean width on finite Euclidean configurations, including
the insertion increment and the derivative at an old origin. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S U : Finset E}

def price (S : Finset E) : ℝ := if h : S.Nonempty then meanWidth S h else 0
def marginal (S : Finset E) (x : E) := price (insert x S)-price S
def shade (S : Finset E) (v : E) :=
  Real.sqrt (2*Real.pi) * ∫ u in normalConeAtZero S, max ⟪u,v⟫ 0 ∂stdGaussian E

omit [BorelSpace E] in
theorem price_of (hs : S.Nonempty) : price S = meanWidth S hs := dite_eq_left hs
theorem pair (x y : E) : price {x,y} = dist x y :=
  (price_of (insert_nonempty _ _)).trans (meanWidth_pair x y)
theorem one (x : E) : price {x}=0 := by simpa using pair x x
theorem three (x y z : E) : 2*price {x,y,z} = dist x y+dist y z+dist z x := by
  rw [price_of (insert_nonempty _ _),meanWidth_triangle]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_le (hs : S.Nonempty) (h : S ⊆ U) (u : E) :
    support S hs u ≤ support U (hs.mono h) u := by
  unfold support
  exact sup'_le _ _ (fun i hi => le_sup' (fun x => ⟪u,x⟫) (h hi))

theorem mono (hs : S.Nonempty) (h : S ⊆ U) : price S ≤ price U := by
  rw [price_of hs,price_of (hs.mono h)]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_support _ _)
    (integrable_support _ _) (support_le hs h)) (Real.sqrt_nonneg _)

theorem nonneg (hs : S.Nonempty) (z : E) : 0 ≤ marginal S z :=
  sub_nonneg.mpr (mono hs (subset_insert ..))

theorem dec (hs : S.Nonempty) (h : S ⊆ U) (z : E) :
    marginal U z ≤ marginal S z := by
  unfold marginal
  rw [price_of (insert_nonempty ..),price_of (hs.mono h),
    price_of (insert_nonempty ..),price_of hs]
  unfold meanWidth
  rw [← mul_sub,←mul_sub,
    ←integral_sub (integrable_support _ _) (integrable_support _ _),
    ←integral_sub (integrable_support _ _) (integrable_support _ _)]
  refine mul_le_mul_of_nonneg_left (integral_mono
    ((integrable_support _ _).sub (integrable_support _ _))
    ((integrable_support _ _).sub (integrable_support _ _)) ?_) (Real.sqrt_nonneg _)
  intro u
  simp only [support_insert _ (hs.mono h),support_insert _ hs]
  have hh := support_le hs h u
  simp only [max_def]
  split_ifs <;> linarith

theorem estimate (x : E) {z : E} (hz : z ∈ S) : marginal S x ≤ dist x z := by
  have h := dec (singleton_nonempty _) (singleton_subset_iff.mpr hz) x
  simpa only [marginal,pair,one,sub_zero] using h

theorem reach (S : Finset E) (x y : E) :
    price (insert x S) - price (insert y S) ≤ dist x y := by
  have h := estimate x (mem_insert_self y S)
  have he := mono (insert_nonempty ..) (insert_subset_insert x (subset_insert y S))
  unfold marginal at h
  linarith only [h,he]

theorem derivative (h0 : 0 ∈ S) (x : E) :
    HasDerivWithinAt (fun t : ℝ => price (insert (t • x) S)) (shade S x) (Set.Ioi 0) 0 := by
  simp only [price_of (insert_nonempty ..)]
  exact hasDerivWithinAt_meanWidth_insert h0 x

end BOne.Width

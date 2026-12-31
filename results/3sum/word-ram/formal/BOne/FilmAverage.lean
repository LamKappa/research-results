import BOne.FilmPartition

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! The ordered averaging inequality without differentiating a length
profile at a zero coordinate. -/
open Filter Topology
variable {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Field K] [Infinite K] (p : I) (f : Tensor K (Option I) →+* NNReal)
  (hf : Monotone f) {m : ℕ} {a : ℝ} {v b : I → ℝ} {r : Fin m → ℝ}

omit [Fintype I] [Nonempty I] in
theorem below_b (hv : ∀ i, 0 < v i) (hb : ∀ i, v i < b i)
    (j : Fin m) : ∀ i, 0 < interior p b v j i := by
  intro i
  unfold interior
  split
  · exact (hv i).trans (hb i)
  linarith only [mul_le_mul_of_nonneg_right (frac j).1 (hv i).le,hb i]

include hf
theorem profile_step (hv : ∀ i, 0 < v i) (hr : ∀ j, 0 < r j) (t : ℝ)
    (ht : 0 < t) (j : Fin m) (a : ℝ) :
    profile f (step p v r t j) = (m:ℝ)⁻¹ * ((m:ℝ)*r j)^(1-a) *
      quotient p f a v (m*r j*t) * t^(1-a) := by
  have hm : 0 < m := j.pos
  have he : step p v r t j = (m:ℝ)⁻¹ • spike p v (m*r j*t) := by
    funext i
    by_cases hi : i=p
    · simp only [step,spike,hi,↓reduceIte,Pi.smul_apply,smul_eq_mul]
      field_simp
    simp [step,spike,hi]
  have hmt : 0 < (m:ℝ)*r j*t := by have := hr j;positivity
  rw [he]
  have hq : ((m:ℝ)*r j*t)^(1-a) =
      ((m:ℝ)*r j)^(1-a)*t^(1-a) :=
    Real.mul_rpow (by have := hr j;positivity) ht.le
  have hs := (scaling_polynomial f hf).scale_smul (spike_pos p hv hmt)
    (by positivity : 0 < (m:ℝ)⁻¹)
  change profile f _ = (m:ℝ)⁻¹ * profile f _ at hs
  rw [hs,quotient,hq]
  have hp : 0 < ((m:ℝ)*r j)^(1-a) := by have := hr j;positivity
  field_simp

theorem weighted_average (ha : 0 ≤ a)
    (he : ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n):ℝ) = (n:ℝ)^a)
    (hm : 0 < m) (hv : ∀ i, 0 < v i) (hb : ∀ i, v i < b i)
    (hr : ∀ j, 0 < r j) (ht : ∑ j, r j = 1) :
    ∑ j, (m:ℝ)⁻¹ * ((m:ℝ)*r j)^(1-a) * profile f (interior p b v j) ≤ profile f b := by
  have hp (i) := (hv i).trans (hb i)
  obtain ⟨c,C,hc,hH⟩ := face p f hf ha he hv
  let z (j) := (m:ℝ)*r j
  let d (j) := (m:ℝ)⁻¹ * (z j)^(1-a)
  let w (j) (t : ℝ) := d j * profile f (residual p b v r t j)
  have hz (j) : 0 < z j := mul_pos (by positivity) (hr j)
  refine cascade (profile_pos hf hp) hc _ hH z hz w _ ?_ ?_
  · intro j
    have hq : ContinuousAt (profile f) (interior p b v j) :=
      (scaling_polynomial f hf).scale_continuous (below_b p hv hb j)
    have hs := (residual_continuous p b v r j).continuousAt (x:=0)
    rw [←residual_zero p b v r j] at hq ⊢
    have hq' : Tendsto (fun t => profile f (residual p b v r t j))
        (𝓝 0) (𝓝 (profile f (residual p b v r 0 j))) :=
      hq.tendsto.comp hs.tendsto
    exact (hq'.mono_left nhdsWithin_le_nhds).const_mul (d j)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hp p))]
    with t t0 tb
  have t0 : 0 < t := t0
  have hw := spike_pos p hv t0
  have hu : ∀ i, spike p v t i < b i := by
    intro i
    unfold spike
    split
    · subst i
      exact tb
    exact hb i
  have hs (j) : ∀ i, 0 < step p v r t j i :=
    spike_pos p (fun i => mul_pos (by positivity) (hv i)) (mul_pos (hr j) t0)
  have he' := step_sum p v hm ht t
  constructor
  · intro j
    have hr' (i) : 0 < residual p b v r t j i := by
      unfold residual rest
      linarith only [hu i,partial_bound hs he' j i]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hz j).le _))
      (profile_pos hf hr').le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t^(1-a))
  have hh := partition f hf b _ _ hw hu hs he'
  rw [sum_mul,mul_assoc,quotient,div_mul_cancel₀ _ (by positivity : t^(1-a) ≠ 0)]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro j _
  rw [profile_step p f hf hv hr t t0 j a]
  unfold w d z residual
  ring

end BOne.Filtration

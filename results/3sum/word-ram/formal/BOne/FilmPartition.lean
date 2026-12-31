import BOne.FilmFace
import BOne.FilmCascade

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

open Filter Topology
variable {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Field K] [Infinite K] {m : ℕ}

def rest (b w : I → ℝ) (M : Fin m → I → ℝ) (j : Fin m) (i : I) :=
  b i + w i - 2*(∑ k ∈ Iic j,M k i)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem partial_bound {w : I → ℝ} {M : Fin m → I → ℝ} (hp : ∀ j i, 0 < M j i)
    (hw : ∀ i, ∑ k, M k i = w i) (j : Fin m) (i : I) :
    ∑ k ∈ Iic j, M k i ≤ w i := by
  rw [←hw]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => (hp k i).le)

theorem partition (f : Tensor K (Option I) →+* NNReal) (hf : Monotone f)
    (b w : I → ℝ) (M : Fin m → I → ℝ)
    (hw : ∀ i, 0 < w i) (h : ∀ i, w i < b i)
    (hp : ∀ j i, 0 < M j i) (he : ∀ i, ∑ k, M k i = w i) :
    ∑ j, profile f (rest b w M j) * profile f (M j) ≤ profile f b * profile f w := by
  let B (j : Fin m) (i : I) := ∑ k ∈ Iio j, M k i
  have eq (j : Fin m) (i : I) : B j i + M j i = ∑ k ∈ Iic j, M k i := by
    have hh : Iic j = insert j (Iio j) := by
      ext k
      simp only [mem_Iic, mem_insert, mem_Iio]
      exact le_iff_eq_or_lt
    rw [hh,sum_insert (by simp),add_comm]
  have mid := partial_bound hp he
  refine continuum f hf B _ _ _ _ (fun j i => sum_nonneg (fun k _ => (hp k i).le))
    ?_ hp (fun i => (hw i).trans (h i)) hw ?_ ?_ ?_ ?_
  · intro j i
    unfold rest
    linarith only [mid j i,h i]
  · intro i j k hk
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg (fun l hl => mem_Iio.mpr ((mem_Iic.mp hl).trans_lt hk))
      (fun l _ _ => (hp l i).le)
  · intro j i
    rw [eq]
    exact (mid j i).trans (h i).le
  · intro j i
    rw [eq]
    exact mid j i
  intro j i
  rw [eq,rest,sub_add_cancel]

def fraction (j : Fin m) := 1 - 2*((j.val:ℝ)+1)/m
def interior (p : I) (b v : I → ℝ) (j : Fin m) (i : I) :=
  if i=p then b i else b i + fraction j * v i
def step (p : I) (v : I → ℝ) (r : Fin m → ℝ) (t : ℝ) (j : Fin m) :=
  spike p ((m:ℝ)⁻¹ • v) (r j * t)
def residual (p : I) (b v : I → ℝ) (r : Fin m → ℝ) (t : ℝ) :=
  rest b (spike p v t) (step p v r t)

theorem frac (j : Fin m) : -1 ≤ fraction j ∧ fraction j ≤ 1 := by
  have hm : 0 < m := j.pos
  have hj : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
  unfold fraction
  have hu : 2*((j.val:ℝ)+1)/m ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

omit [Fintype I] [Nonempty I] in
theorem step_sum (p : I) (v : I → ℝ) {r : Fin m → ℝ} (hm : 0 < m)
    (he : ∑ j, r j = 1) (t : ℝ) (i : I) :
    ∑ j, step p v r t j i = spike p v t i := by
  by_cases h : i=p
  · simp [step,spike,h,←sum_mul,he]
  simp only [step,spike,h,↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Pi.smul_apply,smul_eq_mul]
  rw [←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

omit [Fintype I] [Nonempty I] in
theorem residual_zero (p : I) (b v : I → ℝ) (r : Fin m → ℝ) (j : Fin m) :
    residual p b v r 0 j = interior p b v j := by
  funext i
  by_cases h : i=p
  · simp [residual,step,spike,h,rest,interior]
  simp only [residual,rest,step,spike,h,↓reduceIte,sum_const,Fin.card_Iic,nsmul_eq_mul,
    Pi.smul_apply,smul_eq_mul,interior,fraction]
  push_cast
  ring

omit [Fintype I] [Nonempty I] in
theorem residual_continuous (p : I) (b v : I → ℝ) (r : Fin m → ℝ) (j : Fin m) :
    Continuous (fun t => residual p b v r t j) := by
  apply continuous_pi
  intro i
  by_cases h : i=p <;> simp only [residual,rest,spike,step,h,↓reduceIte] <;> fun_prop

end BOne.Filtration

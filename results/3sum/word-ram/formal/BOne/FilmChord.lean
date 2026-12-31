import BOne.FilmMean
import BOne.FilmParabola

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Ordered concavity of the profile raised to the inverse old-site
exponent. First, strict variation in every coordinate but the pivot. -/
open Filter Topology
def blend {I : Type} (x y : I → ℝ) (t : ℝ) (i : I) := (1-t)*x i + t*y i

theorem blend_pos {I : Type} {x y : I → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ∀ i, 0 < blend x y t i := by
  intro i
  unfold blend
  rcases ht.1.eq_or_lt with h|h
  · simpa [←h] using hx i
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hx _).le)
    (mul_pos h (hy _))

variable {I K : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field K] [Infinite K]
  (p : I) (f : Tensor K (Option I) →+* NNReal) (hf : Monotone f) {a : ℝ} {x y : I → ℝ}

include hf
theorem height_continuous (a : ℝ) (hx : ∀ i, 0 < x i) : ContinuousAt (height f a) x := by
  have h : ContinuousAt (profile f) x := (scaling_polynomial f hf).scale_continuous hx
  exact h.rpow_const (.inl (profile_pos hf hx).ne')

theorem strict_chord (ha : 0 < a)
    (he : ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n):ℝ) = (n:ℝ)^a)
    (hx : ∀ i, 0 < x i) (_hy : ∀ i, 0 < y i) (hp : x p = y p)
    (ho : ∀ i, i ≠ p → x i < y i) :
    ChordMean (fun u => height f a (blend x y u)) := by
  intro t ht ht' r hr h1 h2 m hm
  let v (i : I) := if i=p then x p / 2 else r*(y i - x i)
  have hv (i) : 0 < v i := by
    unfold v
    split
    · exact half_pos (hx p)
    exact mul_pos hr (sub_pos.mpr (ho i ‹_›))
  have hs (i) : v i < blend x y t i := by
    unfold v blend
    split
    · subst i
      rw [←hp]
      linarith [hx p]
    linarith only [hx i,mul_lt_mul_of_pos_right h1 (sub_pos.mpr (ho i ‹_›))]
  have eq (j : Fin m) :
      blend x y (t+r*fraction j) = interior p (blend x y t) v j := by
    funext i
    by_cases h : i=p
    · simp only [blend,h,interior,↓reduceIte,←hp]
      ring
    simp only [blend,v,interior,h,↓reduceIte]
    ring
  simp_rw [eq]
  exact mean p f hf ha he hm hv hs

theorem strict_average (ha : 0 < a)
    (he : ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n):ℝ) = (n:ℝ)^a)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hp : x p = y p)
    (ho : ∀ i, i ≠ p → x i < y i) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)*height f a x + t*height f a y ≤ height f a (blend x y t) := by
  have h : ContinuousOn (fun u => height f a (blend x y u)) (Set.Icc 0 1) := by
    intro u hu
    have hc : ContinuousAt (blend x y) u := by unfold blend;fun_prop
    exact ((height_continuous f hf a (blend_pos hx hy hu)).comp hc).continuousWithinAt
  have h0 : blend x y 0 = x := by ext;simp [blend]
  have h1 : blend x y 1 = y := by ext;simp [blend]
  simpa only [h0,h1] using concave _ h (strict_chord p f hf ha he hx hy hp ho) ht

end BOne.Filtration

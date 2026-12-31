import BOne.FilmRadix
import BOne.FilmLower
import BOne.FilmLimit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Uniform constant factors between the continuum value at a thin
integral vector and the shared diagonal to the power supplied by
the character. -/
open Filter Topology
variable {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable [Field K] [Infinite K] (p : I) (f : Tensor K (Option I) →+* NNReal)
  (hf : Monotone f)
include hf

def shape (p : I) (k : ℕ) := fun i => (thin p k i : ℝ)

theorem scale_integer (L : I → ℕ) (h : ∀ i, 0 < L i) :
    Tendsto (fun m : ℕ => (f (polynomial K (fun i => m*L i)):ℝ) / m) atTop
      (𝓝 (profile f (fun i => (L i:ℝ)))) := by
  have hr (i) : (0:ℝ) < L i := by exact_mod_cast h i
  refine (scaling_polynomial f hf).limit hr tendsto_natCast_atTop_atTop (fun i => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem estimate_integer (L : I → ℕ) (h : ∀ i, 0 < L i) :
    (f (polynomial K L):ℝ) ≤ profile f (fun i => (L i:ℝ)) ∧
      profile f (fun i => (L i:ℝ)) ≤ Fintype.card I*(f (polynomial K L):ℝ) := by
  constructor
  · apply ge_of_tendsto (scale_integer f hf L h)
    filter_upwards [eventually_gt_atTop 0] with m hm
    apply (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast polynomial_dilate K L m f hf
  apply le_of_tendsto (scale_integer f hf L h)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hs := split_digits K hm (B:=L) (C:=fun i => m*L i) (fun _ => le_rfl)
  have hl := hf (polynomial_rank K (fun _ : I => m))
  rw [map_natCast,sum_const,card_univ,smul_eq_mul] at hl
  have hr := hf hs
  rw [map_mul] at hr
  have hh : (f (polynomial K (fun i => m*L i)):ℝ) ≤
      ↑(Fintype.card I * m) * (f (polynomial K L):ℝ) := by
    exact_mod_cast hr.trans (mul_le_mul_left hl _)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
  push_cast at hh
  exact hh.trans_eq (by ring)

theorem uniform {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n):ℝ) = (n:ℝ)^a)
    {k : ℕ} (hk : 0 < k) :
    (k:ℝ)^a ≤ profile f (shape p k) ∧
      profile f (shape p k) ≤ Fintype.card I *
         (((others p).card+1:ℝ)^a * (k:ℝ)^a) := by
  obtain ⟨l,u⟩ := estimate_integer f hf (thin p k)
    (by intro i;unfold thin;split <;> omega)
  constructor
  · rw [←he k hk]
    exact (NNReal.coe_le_coe.mpr (thin_lower p f hf k)).trans l
  apply u.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs := NNReal.coe_le_coe.mpr (hf (thin_upper p k))
  rw [thin_sum,he _ (by positivity)] at hs
  refine hs.trans ?_
  rw [←Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ ha
  unfold others
  push_cast
  linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]

end BOne.Filtration

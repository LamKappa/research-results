import BOne.FilmAverage

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Select grade lengths by the powered values on the ordered chord. -/
variable {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Field K] [Infinite K] (p : I) (f : Tensor K (Option I) →+* NNReal)
  (hf : Monotone f) {m : ℕ} {a : ℝ} {v b : I → ℝ}

def height (a : ℝ) (b : I → ℝ) := (profile f b)^a⁻¹

theorem optimal (ha : 0 < a) (hm : 0 < m) {W : Fin m → ℝ} (hW : ∀ i, 0 < W i)
    {U : ℝ} (_hU : 0 < U)
    (h : ∀ r : Fin m → ℝ, (∀ i, 0 < r i) → (∑ i, r i) = 1 →
      ∑ i, (m:ℝ)⁻¹ * ((m:ℝ)*r i)^(1-a)*W i ≤ U) :
    (∑ i, (W i)^a⁻¹) / m ≤ U^a⁻¹ := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let L := fun i => (W i)^a⁻¹
  have hp (i) : 0 < L i := Real.rpow_pos_of_pos (hW i) _
  let S := ∑ i, L i
  have hs : 0 < S := sum_pos (fun i _ => hp i) univ_nonempty
  let u := S/m
  have hu : 0 < u := by unfold u;positivity
  let r := fun i => L i/S
  have hr (i) : 0 < r i := div_pos (hp i) hs
  have ht : ∑ i, r i = 1 := by unfold r;rw [←sum_div];exact div_self hs.ne'
  have e (i) : (m:ℝ)⁻¹ * ((m:ℝ)*r i)^(1-a)*W i = r i*u^a := by
    have hx : W i = (m*r i*u)^a := by
      rw [show m*r i*u = L i by unfold u r;field_simp]
      exact (Real.rpow_inv_rpow (hW i).le ha.ne').symm
    have hm' : 0 < (m:ℝ)*r i := mul_pos (by positivity) (hr i)
    rw [hx,Real.mul_rpow hm'.le hu.le,←mul_assoc, mul_assoc (m:ℝ)⁻¹,
      ←Real.rpow_add hm',sub_add_cancel,Real.rpow_one,inv_mul_cancel_left₀ (by positivity)]
  have hh := h r hr ht
  simp_rw [e] at hh
  rw [←sum_mul,ht,one_mul] at hh
  have he := Real.rpow_le_rpow (by positivity) hh (inv_nonneg.mpr ha.le)
  rwa [Real.rpow_rpow_inv hu.le ha.ne'] at he

include hf
theorem mean (ha : 0 < a)
    (he : ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n):ℝ) = (n:ℝ)^a)
    (hm : 0 < m) (hv : ∀ i, 0 < v i) (hb : ∀ i, v i < b i) :
    (∑ j : Fin m, height f a (interior p b v j)) / m ≤ height f a b := by
  exact optimal ha hm (fun j => profile_pos hf (below_b p hv hb j))
    (profile_pos hf fun i => (hv i).trans (hb i))
      (fun _ => weighted_average p f hf ha.le he hm hv hb)

end BOne.Filtration

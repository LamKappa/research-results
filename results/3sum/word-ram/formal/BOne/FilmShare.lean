import BOne.FilmPairs

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Growth exponent for a multiplication with one length held at one.
The upper estimate uses the Vandermonde construction of
OAI/LinearAlgebra/MatrixExponent/Rectangle/Profile/Pairing.lean
(polynomial_rank). Apache-2.0, OpenAI, d8a83e95f2784780115951f4e26343f0de305676.
The shared index skips the factor with the single coordinate. -/
open OAI.LinearAlgebra
variable {I : Type} [Fintype I] [DecidableEq I] (p : I)

def old := (univ : Finset (Option I)).erase (some p)
def thin (k : ℕ) (i : I) := if i=p then 1 else k

theorem has_output : none ∈ old p := by simp [old]
theorem thin_sum (k : ℕ) :
    ∑ i, thin p k i = ((univ : Finset I).erase p).card*k+1 := by
  rw [←sum_erase_add _ _ (mem_univ p)]
  have hs : ∑ i ∈ (univ : Finset I).erase p, thin p k i =
      ((univ : Finset I).erase p).card*k := by
    have he (i : I) (h : i ∈ univ.erase p) : thin p k i = k :=
      ite_eq_right (mem_erase.mp h).1
    rw [sum_congr rfl he,sum_const,smul_eq_mul]
  rw [hs]
  simp [thin]

variable {K : Type} [Field K]

theorem shared_price {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (U : Finset S) (hu : U.Nonempty) (f : Tensor K S →+* NNReal) (hf : Monotone f) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ n : ℕ, 0 < n → (f (Tensor.shared K U n) : ℝ) = (n:ℝ)^a := by
  apply TensorSpectrum.exists_power_of_monotone_multiplicative
  · intro m n _ _
    rw [Tensor.shared_mul,map_mul,NNReal.coe_mul]
  · intro m n _ h
    exact NNReal.coe_le_coe.mpr (hf (Tensor.shared_mono _ _ hu h))
  intro n hn
  have hu' := hf (Tensor.shared_mono K U hu hn)
  rw [Tensor.shared_one,map_one] at hu'
  have ht := hf (Tensor.shared_subset K (subset_univ U) n)
  rw [Tensor.shared_all,map_natCast] at ht
  exact_mod_cast And.intro hu' ht

theorem thin_upper [Infinite K] (k : ℕ) :
    polynomial K (thin p k) ≤ Tensor.shared K (old p) (∑ i, thin p k i) := by
  let _ : Nonempty I := ⟨p⟩
  let L := thin p k
  let m := ∑ i, L i
  let v (i : Fin m) := Infinite.natEmbedding K i.val
  let M := Matrix.vandermonde v
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr ((Infinite.natEmbedding K).injective.comp Fin.val_injective))
  let f : (s : Option I) → leg L s → Fin m → K
    | none,u,l => M⁻¹ u l
    | some _,u,l => v l ^ u.val
  refine ⟨f,fun x => ?_⟩
  change (∀ s,leg L s) at x
  change (Raw.ofTable (leg L) (entry K L)).coeff x =
    ∑ l : Fin m, ∏ s, ∑ y : Fin m, f s (x s) y *
      (if y=Raw.port (old p) s l then (1:K) else 0)
  rw [Raw.coeff_ofTable]
  have he (s : Option I) (l : Fin m) : f s (x s) (Raw.port (old p) s l) = f s (x s) l := by
    by_cases hh : s = some p
    · subst s
      have hh' : (x (some p)).val < 1 := by
        simpa [leg,length,L,thin] using (x (some p)).isLt
      simp [f,show (x (some p)).val = 0 by omega]
    simp [Raw.port,old,hh]
  simp only [mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq',he,Fintype.prod_option,
    f,prod_pow_eq_pow_sum]
  let b : Fin m := ⟨∑ i, (x (some i)).val,
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (x (some i)).isLt)⟩
  let a : Fin m := x none
  change entry K L x = (M⁻¹ * M) a b
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
  change (if b.val=a.val then (1:K) else 0) = _
  simp only [Fin.ext_iff,eq_comm]

theorem old_price (f : Tensor K (Option I) →+* NNReal) (hf : Monotone f) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n) : ℝ) = (n:ℝ)^a :=
  shared_price (old p) ⟨none,has_output p⟩ f hf

end BOne.Filtration

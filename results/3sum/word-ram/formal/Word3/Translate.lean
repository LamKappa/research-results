import Word3.Reindex
import OAI.LinearAlgebra.MatrixExponent.Prices.Space
import OAI.LinearAlgebra.SpectralBooks.Spectrum

/-! A normalized spectral homomorphism in one convention gives an actual
normalized point in the other. The maps preserve sums on the full
coefficient space, including off-diagonal blocks. -/
noncomputable section
namespace Word3.Transfer
open OAI.LinearAlgebra OAI.LinearAlgebra.MatrixExponent.Spectral
open SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {I F : Type} [Fintype I] [Nonempty I] [Field F]

omit [Nonempty I] in
private theorem pushed (T : MatrixExponent.Spectral.Raw F I) {W : I → Type}
    (f : ∀ i, T.leg i → W i) (hf : ∀ i, Function.Injective (f i))
    (g : T.term → (i : I) → W i → F)
    (hg : ∀ a i x, g a i (f i x) = T.factor a i x)
    (hz : ∀ a i y, (∀ x, f i x ≠ y) → g a i y = 0) (y : ∀ i, W i) :
    pushCoeff (fun x i => f i (x i)) T.coeff y = ∑ a, ∏ i, g a i (y i) := by
  by_cases hs : ∀ i, ∃ x, f i x = y i
  · choose x h using hs
    have eq (x' : ∀ i, T.leg i) : (fun i => f i (x' i)) = y ↔ x' = x :=
      ⟨fun e => funext fun i => hf _ ((congrFun e i).trans (h i).symm), by
        rintro rfl
        exact funext h⟩
    simp only [pushCoeff, eq, Fintype.sum_ite_eq']
    simp only [← h, hg, MatrixExponent.Spectral.Raw.coeff]
  · push Not at hs
    obtain ⟨i,hi⟩ := hs
    have ne (x : ∀ i, T.leg i) : (fun j => f j (x j)) ≠ y := fun e => hi _ (congrFun e i)
    simp only [pushCoeff, ne, ↓reduceIte, Finset.sum_const_zero]
    exact (Finset.sum_eq_zero fun a _ => Finset.prod_eq_zero (Finset.mem_univ i) (hz a i _ hi)).symm

omit [Nonempty I] in
private theorem sum_raw (T U : MatrixExponent.Spectral.Raw F I)
    (x : ∀ i, T.leg i ⊕ U.leg i) :
    sumCoeff T.coeff U.coeff x = (T+U).coeff x := by
  have l := pushed T (W := fun i => T.leg i ⊕ U.leg i) (fun _ => Sum.inl)
    (fun _ => Sum.inl_injective) (fun a i => Sum.elim (T.factor a i) (fun _ => 0))
    (fun _ _ _ => rfl) (by intro a i y h; cases y <;> simp_all) x
  have r := pushed U (W := fun i => T.leg i ⊕ U.leg i) (fun _ => Sum.inr)
    (fun _ => Sum.inr_injective) (fun a i => Sum.elim (fun _ => 0) (U.factor a i))
    (fun _ _ _ => rfl) (by intro a i y h; cases y <;> simp_all) x
  unfold sumCoeff
  rw [l,r]
  change _ = ∑ a : T.term ⊕ U.term, ∏ i, (T+U).factor a i (x i)
  rw [Fintype.sum_sum_type]
  rfl

theorem trAdd (a b : TensorClass.{0} I F) :
    translate (a+b) = translate a + translate b := by
  induction a using Quotient.inductionOn with
  | _ t =>
  induction b using Quotient.inductionOn with
  | _ u =>
  change Tensor.ofRaw (raw (t.add u)) = Tensor.ofRaw (raw t + raw u)
  apply Tensor.ofRaw_eq
  refine MatrixExponent.Spectral.Raw.equiv_coeff (fun _ => Equiv.refl _) ?_
  intro y
  rw [raw_eval]
  have e := sum_raw (raw t) (raw u) y
  rw [show (raw t).coeff = t.coeff from funext (raw_eval _),
      show (raw u).coeff = u.coeff from funext (raw_eval _)] at e
  exact e

def emb : TensorClass.{0} I F →+* Tensor F I where
  toFun := translate
  map_zero' := trZero
  map_one' := trOne
  map_add' := trAdd
  map_mul' := trMul

def nn (f : Tensor F I →+* ℝ) (hf : Monotone f) : Tensor F I →+* ℝ≥0 where
  toFun T := ⟨f T, by
    by_cases h : T = 0
    · simp [h]
    · exact zero_le_one.trans (Tensor.value_one_le hf h)⟩
  map_zero' := NNReal.eq (map_zero f)
  map_one' := NNReal.eq (map_one f)
  map_add' _ _ := NNReal.eq (map_add f _ _)
  map_mul' _ _ := NNReal.eq (map_mul f _ _)

def pullPoint (f : Tensor F I →+* ℝ) (hf : Monotone f) :
    SpectralBooks.normalizedSpectrum (fun a b : TensorClass.{0} I F => a ≤ b) := by
  let m := (nn f hf).comp emb
  exact ⟨m, m.map_zero, m.map_one, m.map_add, m.map_mul,
    fun _ _ h => NNReal.coe_le_coe.mp (hf (monotone h))⟩

theorem pullValue (f : Tensor F I →+* ℝ) (hf : Monotone f) (a : Site I F) :
    ((pullPoint f hf).val (ofRaw a) : ℝ) = f (Tensor.ofRaw (raw a)) := rfl

end Word3.Transfer

import Word3.Translate
import Word3.Atlas
import OAI.LinearAlgebra.SpectralBooks.MaskDiagonal
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Push

/-! Inactive sites have one index in the site representation and
zero-padded legs in the wire representation. The injection below
proves equality of their restriction classes, with the same labels. -/
noncomputable section
namespace Word3.Transfer

open OAI.LinearAlgebra OAI.LinearAlgebra.MatrixExponent.Spectral
open SpectralBooks.SiteTensor
open scoped Classical NNReal
variable {I F : Type} [Fintype I] [Nonempty I] [Field F]
variable [DecidableEq I] {n : ℕ}

def padLeg (U : Finset I) (hn : 0 < n) (i : I) : MaskLeg U (Fin n) i ↪ Fin n where
  toFun a := if h : i ∈ U then a h else ⟨0,hn⟩
  inj' := by
    intro v w h
    funext hi
    simpa [hi] using h

omit [Fintype I] [Nonempty I] in
theorem pad_value (U : Finset I) (hn : 0 < n) (i : I) (a : Fin n) :
    padLeg U hn i (fun _ => a) = MatrixExponent.Spectral.Raw.port U i a := by
  by_cases hi : i ∈ U <;> simp [padLeg, MatrixExponent.Spectral.Raw.port, hi]

def full (F : Type) [Field F] (U : Finset I) (n : ℕ) : Site I F :=
  ⟨fun _ => Fin n, fun _ => inferInstance, (MatrixExponent.Spectral.Raw.shared F U n).coeff⟩

def basis (F : Type) [Field F] (U : Finset I) (n : ℕ) :
    ((i : I) → MaskLeg U (Fin n) i) → F :=
  SpectralBooks.Crossing.basisTensor (fun (a : Fin n) i (_ : i ∈ U) => a)

def padded (F : Type) [Field F] (U : Finset I) (n : ℕ) (y : I → Fin n) : F :=
  (MatrixExponent.Spectral.Raw.shared F U n).coeff y

omit [Nonempty I] in
theorem pad_eq (F : Type) [Field F] (U : Finset I) (hn : 0 < n)
    [∀ i, Fintype (MaskLeg U (Fin n) i)] :
    padded F U n =
      pushCoeff (fun x i => padLeg U hn i (x i)) (basis F U n) := by
  let label (a : Fin n) (i : I) : MaskLeg U (Fin n) i := fun _ => a
  have hm : basis F U n = pushCoeff label (fun _ => (1:F)) := by
    funext x
    simp only [basis, SpectralBooks.Crossing.basisTensor, pushCoeff, label]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> first | rfl | solve_by_elim
  rw [hm, pushCoeff_comp]
  funext y
  change (∑ a : Fin n, ∏ i : I,
      if y i = MatrixExponent.Spectral.Raw.port U i a then (1:F) else 0) = _
  simp only [Fintype.prod_boole, pushCoeff, Function.comp_apply, label, pad_value,
    funext_iff, eq_comm]

omit [DecidableEq I] in
theorem raw_eq (T : MatrixExponent.Spectral.Raw F I) :
    Tensor.ofRaw (raw (I := I) (F := F) ⟨T.leg,T.fleg,T.coeff⟩) = Tensor.ofRaw T := by
  apply Tensor.ofRaw_eq
  refine MatrixExponent.Spectral.Raw.equiv_coeff (fun _ => Equiv.refl _) ?_
  intro x
  exact raw_eval _ _

theorem trMask (F : Type) [Field F] (U : Finset I) (hn : 0 < n) :
    translate (ofRaw (SpectralBooks.SiteTensor.Raw.maskDiagonal F U (Fin n))) =
      Tensor.shared F U n := by
  let a := SpectralBooks.SiteTensor.Raw.maskDiagonal F U (Fin n)
  have he : ofRaw a = ofRaw (full F U n) := by
    rw [ofRaw_eq_iff]
    unfold SpectralBooks.SiteTensor.Raw.Equivalent SpectralBooks.SiteTensor.Raw.Restricts
    let _ : ∀ i, Fintype (MaskLeg U (Fin n) i) := a.finiteLeg
    have h := equivalent_pushCoeff (padLeg U hn) (basis F U n)
    suffices heq : ∀ g : (I → Fin n) → F, g = padded F U n →
        SpectralBooks.Crossing.IsRestriction (basis F U n) g ∧
        SpectralBooks.Crossing.IsRestriction g (basis F U n) by
      exact heq _ rfl
    intro g he
    subst g
    rw [pad_eq F U hn]
    convert h using 3
  change translate (ofRaw a) = _
  rw [he, translated]
  exact raw_eq (MatrixExponent.Spectral.Raw.shared F U n)

end Word3.Transfer

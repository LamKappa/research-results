import OAI.LinearAlgebra.MatrixExponent.Spectral.Semiring
import OAI.LinearAlgebra.SpectralBooks.TensorSemiring

/-! The two upstream presentations of a tensor class have opposite raw
restriction conventions. The induced map on their ordered semirings
is covariant and sends a coefficient table to that same table. -/
noncomputable section
namespace Word3.Transfer

open OAI.LinearAlgebra OAI.LinearAlgebra.MatrixExponent.Spectral
open SpectralBooks.SiteTensor
open scoped Classical

variable {I F : Type} [Fintype I] [Nonempty I] [Field F]

abbrev Site (I F : Type) [Fintype I] := SpectralBooks.SiteTensor.Raw.{0} I F

def raw (T : Site I F) : MatrixExponent.Spectral.Raw F I :=
  MatrixExponent.Spectral.Raw.ofTable T.Leg T.coeff

theorem raw_eval (T : Site I F) (x : ∀ s, (raw T).leg s) : (raw T).coeff x = T.coeff x :=
  MatrixExponent.Spectral.Raw.coeff_ofTable T.Leg T.coeff x

theorem transfer_iff {X Y : Site I F} :
    X.Restricts Y ↔ (raw Y).Restricts (raw X) := by
  rw [MatrixExponent.Spectral.Raw.restricts_iff]
  unfold SpectralBooks.SiteTensor.Raw.Restricts SpectralBooks.Crossing.IsRestriction
  simp only [raw_eval]
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L,fun x => by rw [h x]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)⟩
  · rintro ⟨L,h⟩
    exact ⟨L,fun x => by rw [h x]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)⟩

def translate : TensorClass.{0} I F → Tensor F I :=
  Quotient.lift (fun T : Site I F => Tensor.ofRaw (raw T)) (by
    intro T V h
    exact Tensor.ofRaw_eq ⟨transfer_iff.mp h.2,transfer_iff.mp h.1⟩)

theorem translated (T : Site I F) : translate (ofRaw T) = Tensor.ofRaw (raw T) := rfl

theorem monotone : Monotone (translate (I := I) (F := F)) := by
  intro X Y
  induction X using Quotient.inductionOn with
  | _ T =>
  induction Y using Quotient.inductionOn with
  | _ V =>
  exact fun h => transfer_iff.mp h

theorem trMul (a b : TensorClass.{0} I F) :
    translate (a*b) = translate a * translate b := by
  induction a using Quotient.inductionOn with
  | _ t =>
  induction b using Quotient.inductionOn with
  | _ u =>
  change Tensor.ofRaw (raw (t.mul u)) = Tensor.ofRaw (raw t * raw u)
  apply Tensor.ofRaw_eq
  refine MatrixExponent.Spectral.Raw.equiv_coeff (fun _ => Equiv.refl _) ?_
  intro y
  rw [MatrixExponent.Spectral.Raw.coeff_mul]
  simp only [raw_eval]
  rfl

theorem trZero : translate (0 : TensorClass.{0} I F) = 0 := by
  change Tensor.ofRaw (raw (SpectralBooks.SiteTensor.Raw.zero I F)) =
    Tensor.ofRaw (0 : MatrixExponent.Spectral.Raw F I)
  apply Tensor.ofRaw_eq
  refine MatrixExponent.Spectral.Raw.equiv_coeff
    (fun _ => Equiv.equivOfIsEmpty PEmpty Empty) ?_
  intro x
  exact PEmpty.elim (x (Classical.arbitrary I))

theorem trOne : translate (1 : TensorClass.{0} I F) = 1 := by
  change Tensor.ofRaw (raw (SpectralBooks.SiteTensor.Raw.one I F)) =
    Tensor.ofRaw (1 : MatrixExponent.Spectral.Raw F I)
  apply Tensor.ofRaw_eq
  refine MatrixExponent.Spectral.Raw.equiv_coeff
    (fun _ => Equiv.ofUnique PUnit Unit) ?_
  intro x
  rw [raw_eval]
  change (1:F) = ∑ _ : Unit, ∏ _ : I, (1:F)
  simp

end Word3.Transfer

import BOne.FilmSquare

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! The old sites see a common label. The pivot leg receives only
the zero coordinate, even though the enclosing alphabet is larger. -/
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] (p : I) {k : ℕ}

theorem old_coeff (x : Option I → Fin k) :
    (Raw.shared K (old p) k).coeff x =
      (if (x (some p)).val = 0 then 1 else 0) *
      grade (square p) (selected p K) x := by
  change (∑ j : Fin k, ∏ i : Option I,
    if x i=Raw.port (old p) i j then (1:K) else 0) = _
  rw [Fintype.sum_eq_single (x none),agrees]
  · rw [Fintype.prod_option,←prod_erase_mul _ _ (mem_univ p)]
    have he : (∏ i ∈ others p, if x (some i) = Raw.port (old p) (some i) (x none)
         then (1:K) else 0) =
        if ∀ i ∈ others p, x (some i) = x none then (1:K) else 0 := by
      have e (i) (hi : i ∈ others p) : Raw.port (old p) (some i) (x none) = x none :=
        ite_eq_left (by simp [old,(mem_erase.mp hi).1])
      rw [prod_congr rfl (g:=fun i => if x (some i) = x none then (1:K) else 0)
        (fun i hi => by rw [e _ hi])]
      simp [Finset.prod_ite_zero]
    change _ * ((∏ i ∈ others p, _) * _) = _
    rw [he]
    have e0 : Raw.port (old p) none (x none) = x none := ite_eq_left (has_output p)
    have e1 : (Raw.port (old p) (some p) (x none)).val = 0 := by simp [Raw.port,old]
    rw [e0,ite_eq_left rfl,one_mul,mul_comm]
    simp only [Fin.ext_iff,e1]
  intro j hj
  exact prod_eq_zero (mem_univ none)
    (ite_eq_right (by rw [Raw.port,ite_eq_left (has_output p)];exact Ne.symm hj))

theorem shared_pull (K : Type) [Field K] :
    Tensor.shared K (old p) k ≤ Tensor.array (grade (square p) (selected p (k:=k) K)) := by
  let L := fun (i : Option I) (x : Fin k) =>
    if i = some p then (if x.val = 0 then (1:K) else 0) else 1
  let V := grade (square p) (selected p (k:=k) K)
  let B := Raw.ofTable (fun _ => Fin k) V
  let H (i : Option I) (x y : Fin k) := if y=x then L i x else 0
  refine ⟨H,fun x => ?_⟩
  change (Option I → Fin k) at x
  change (Raw.shared K (old p) k).coeff x = ∑ t : B.term, ∏ i, ∑ y : Fin k,
    (if y=x i then L i (x i) else 0) * B.factor t i y
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true,prod_mul_distrib,←mul_sum]
  have hL : (∏ i, L i (x i)) = if (x (some p)).val = 0 then (1:K) else 0 := by simp [L]
  rw [hL,old_coeff]
  exact congrArg _ (Raw.coeff_ofTable (fun _ => Fin k) V x).symm

theorem thin_lower [Infinite K] (f : Tensor K (Option I) →+* NNReal) (hf : Monotone f)
    (k : ℕ) : f (Tensor.shared K (old p) k) ≤ f (polynomial K (thin p k)) := by
  refine (hf (shared_pull p K)).trans ((grade_price f hf (selected p K) (square p) ?_).trans
    (hf (select_le (p:=p) (K:=K))))
  intro x hx
  rw [penalty_square p hx]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

end BOne.Filtration

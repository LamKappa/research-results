import OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile.Pairing

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Expansion over input pairs with both output sums forced. -/
variable {I : Type} [Fintype I] [Nonempty I]
variable (L R : I → ℕ)

abbrev SitePair (i : Option I) := leg L i × leg R i
abbrev Vector := ∀ i : I, Fin (L i) × Fin (R i)

def extend (x : Vector L R) : ∀ i, SitePair L R i
  | some i => x i
  | none => (⟨∑ i, (x i).1.val,
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (x i).1.isLt)⟩,
    ⟨∑ i, (x i).2.val,
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (x i).2.isLt)⟩)

variable (K : Type) [Field K] [DecidableEq I]

def pairs : Raw K (Option I) :=
  ⟨SitePair L R, Vector L R, fun v i c => if extend L R v i = c then 1 else 0⟩

theorem pairs_coeff (x : ∀ i, SitePair L R i) :
    (pairs L R K).coeff x =
    if extend L R (fun i => x (some i)) none = x none then 1 else 0 := by
  change (∑ v : Vector L R, ∏ s : Option I, if extend L R v s = x s then (1:K) else 0) = _
  rw [Fintype.sum_eq_single (show Vector L R from fun i => x (some i)),Fintype.prod_option]
  · simp [show ∀ i, extend L R (fun j => x (some j)) (some i) = x (some i) from fun _ => rfl]
  intro y hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact prod_eq_zero (mem_univ (some i)) (ite_eq_right hi)

theorem pairs_value :
    Tensor.ofRaw (pairs L R K) = polynomial K L * polynomial K R := by
  unfold polynomial
  rw [←Tensor.ofRaw_mul]
  refine Tensor.ofRaw_eq (Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_)
  change (∀ s,SitePair L R s) at x
  erw [pairs_coeff,Raw.coeff_mul,Raw.coeff_ofTable,Raw.coeff_ofTable]
  change _ = entry K L (fun s => (x s).1) * entry K R (fun s => (x s).2)
  simp only [entry,ite_mul,one_mul,zero_mul,←ite_and]
  congr 1
  exact propext (Prod.ext_iff.trans (and_congr Fin.ext_iff Fin.ext_iff))

variable {W : Option I → Type} [∀ s, Fintype (W s)]
theorem restrict_pair (v : (∀ i, W i) → K) (P : ∀ i, W i → SitePair L R i → K)
    (h : ∀ x, v x = ∑ y : Vector L R,
      P none (x none) (extend L R y none) * ∏ i, P (some i) (x (some i)) (y i)) :
    Profile.array v ≤ polynomial K L * polynomial K R := by
  rw [←pairs_value L R K]
  refine ⟨P,fun x => ?_⟩
  change (∀ i, W i) at x
  rw [Raw.coeff_ofTable,h]
  change _ = ∑ y : Vector L R, ∏ i : Option I, ∑ t : SitePair L R i,
    P i (x i) t * (if extend L R y i = t then (1:K) else 0)
  simp only [mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq,Fintype.prod_option]
  rfl

end BOne.Filtration

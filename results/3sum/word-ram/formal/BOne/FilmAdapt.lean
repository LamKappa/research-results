import BOne.FilmPairs
import BOne.FilmRow

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! The whole adapted output, including unequal lengths. -/
open Polynomial
variable {I : Type} [Fintype I] {L R : I → ℕ}
abbrev Rows (L R : I → ℕ) := ∀ i, Row (L i) (R i)
variable (K : Type) [Field K] [DecidableEq I]

def out {n m : ℕ} (d k : ℕ) (j : Fin n × Fin m) : K :=
  if j.1.val + j.2.val = d+k then ((X+1:K[X])^j.2.val).coeff k else 0

def transformed (v : Rows L R) (d k : ℕ) : K :=
  if (∑ i, (v i).degree) + ∑ i, (v i).k = d+k then
    ((X+1:K[X])^(∑ i, (v i).q) * X^(∑ i, (v i).k)).coeff k else 0

theorem sum_coeff (v : Rows L R) (k : ℕ) :
    ((X+1:K[X])^(∑ i, (v i).q) * X^(∑ i, (v i).k)).coeff k =
    ∑ y : Vector L R, ((X+1:K[X])^(∑ i, (y i).2.val)).coeff k *
      ∏ i, (v i).localMap K (y i) := by
  have he : (X+1:K[X])^(∑ i, (v i).q) * X^(∑ i, (v i).k) =
      ∏ i, ∑ j : Fin (L i) × Fin (R i), C ((v i).localMap K j)*(X+1:K[X])^j.2.val := by
    simp only [Row.transform, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [he,Fintype.prod_sum,Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib,←map_prod,prod_pow_eq_pow_sum,coeff_C_mul,mul_comm]

variable [Nonempty I]

theorem eval (v : Rows L R) (d k : ℕ) :
    transformed K v d k = ∑ y : Vector L R, out K d k (extend L R y none) *
      ∏ i, (v i).localMap K (y i) := by
  rw [transformed,sum_coeff]
  simp only [ite_sum_zero]
  apply sum_congr rfl
  intro y _
  by_cases hn : (∏ i, (v i).localMap K (y i)) = 0
  · simp [hn]
  have hd : (∑ i, (y i).1.val) + (∑ i, (y i).2.val) =
      (∑ i, (v i).degree) + ∑ i, (v i).k := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i hi => (v i).hit (fun h => hn (prod_eq_zero hi h))
  simp only [out,extend,hd,ite_mul,zero_mul]

omit [Nonempty I] [DecidableEq I] in
theorem nonzero {v : Rows L R} {d k : ℕ} (h : transformed K v d k ≠ 0) :
    ∑ i, (v i).k ≤ k := by
  unfold transformed at h
  rw [coeff_mul_X_pow'] at h
  by_contra hq
  simp [hq] at h

omit [Nonempty I] [DecidableEq I] in
theorem on_grade (v : Rows L R) (d : ℕ) :
    transformed K v d (∑ i, (v i).k) = if ∑ i, (v i).degree = d then 1 else 0 := by
  have h (k : ℕ) : ((X+1:K[X])^k).coeff 0 = 1 := by
    change constantCoeff ((X+1:K[X])^k) = 1
    have hh : constantCoeff (X:K[X])=0 := by change (X:K[X]).coeff 0 = 0;simp
    rw [map_pow,map_add,hh,map_one,zero_add,one_pow]
  simp [transformed,coeff_mul_X_pow',h]

end BOne.Filtration

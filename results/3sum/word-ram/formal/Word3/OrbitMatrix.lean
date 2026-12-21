import Word3.OrbitAverage
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Field.ZMod

/-!
Uniform matrices over a finite field. The coefficient vectors are indexed by
input coordinates. For each fixed nonzero argument the evaluation mapping
onto the output group is surjective, hence uniform.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators

variable {I K V : Type*} [Fintype I] [Field K] [AddCommGroup V] [Module K V]

def matrix (A : I → V) : (I → K) →ₗ[K] V where
  toFun x := ∑ i, x i • A i
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

def column (x : I → K) : (I → V) →+ V where
  toFun A := matrix A x
  map_zero' := by simp [matrix]
  map_add' A B := by simp [matrix,smul_add,sum_add_distrib]

theorem column_surjective (x : I → K) (hx : x ≠ 0) :
    Function.Surjective (column x : (I → V) →+ V) := by
  classical
  have hi : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact hx (funext hh)
  obtain ⟨i,hi⟩ := hi
  intro v
  let A := fun j => if i = j then (x i)⁻¹ • v else 0
  refine ⟨A,?_⟩
  change (∑ j, x j • A j) = v
  rw [sum_eq_single i]
  · simp [A,smul_smul,hi]
  · intro j _ hj
    simp [A,Ne.symm hj]
  · simp

variable [DecidableEq I] [Fintype V]

theorem matrix_average (x : I → K) (hx : x ≠ 0) (f : V → ℝ) :
    (𝔼 A : I → V, f (matrix A x)) = 𝔼 v, f v :=
  avg_surj (column x) (column_surjective x hx) f

theorem matrix_collision {x y : I → K} (h : x ≠ y) :
    (𝔼 A : I → V, flag (matrix A x = matrix A y)) = 1 / Fintype.card V := by
  have he (A : I → V) :
      flag (matrix A x = matrix A y) = flag (matrix A (x-y) = 0) := by
    rw [map_sub,sub_eq_zero]
  rw [avg_congr he,matrix_average (x-y) (sub_ne_zero.mpr h) (fun a : V => flag (a=0)),avg_eq]

end Word3.Orbit

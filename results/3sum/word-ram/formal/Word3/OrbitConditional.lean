import Word3.OrbitShift

/-!
Fix one block of output bits for one input coefficient at a time.
The number of candidates for this single choice is independent of the
number of input columns and blocks. Averaging over this finite choice
recovers the prior conditional bound exactly.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit.Shifts
open Finset
open scoped Classical BigOperators

variable {G I : Type*} [Fintype G] {k n : ℕ}

private theorem matrix_update (R : Fin n → Shift k) (g : Binary n) (j : Fin n) (v : Shift k) :
    matrix (Function.update R j v) g =
      (∑ x ∈ univ.erase j, g x • R x) + g j • v := by
  change (∑ x, g x • Function.update R j v x) = _
  rw [←sum_erase_add _ _ (mem_univ j),Function.update_self]
  exact congrArg (· + g j • v) (sum_congr rfl fun x hx => by
    rw [Function.update_of_ne (mem_erase.mp hx).1])

private theorem matrix_update_zero (R : Fin n → Shift k) (g : Binary n) (j : Fin n)
    (v : Shift k) (hg : g j = 0) : matrix (Function.update R j v) g = matrix R g := by
  rw [matrix_update,hg,zero_smul,add_zero]
  change _ = ∑ x, g x • R x
  rw [←sum_erase_add _ (fun x => g x • R x) (mem_univ j),hg,zero_smul,add_zero]

variable (D : Design G k) (a : ℝ)

private theorem matrix_update_fresh (R : Fin n → Shift k) (g : Binary n) (j : Fin n)
    (hg : g j ≠ 0) :
    (𝔼 v : Shift k, localCost D a (matrix (Function.update R j v) g)) = moment a D := by
  have h1 : g j = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide +kernel) _ hg
  simp only [matrix_update,h1,one_smul]
  rw [←local_average]
  exact Fintype.expect_equiv (Equiv.addLeft (∑ x ∈ univ.erase j, g x • R x)) _ _ fun _ => rfl

variable [DecidableEq I]

def write (R : Rows I n k) (i : I) (j : Fin n) (v : Shift k) : Rows I n k :=
  Function.update R i (Function.update (R i) j v)

theorem term_other (S : Chosen I n) (R : Rows I n k) (g : Binary n)
    (i : I) (j : Fin n) (v : Shift k) {b : I} (h : b ≠ i) :
    term D a (insert (i,j) S) (write R i j v) g b = term D a S R g b := by
  have he : settled (insert (i,j) S) b g ↔ settled S b g := by
    simp [settled,h]
  simp only [term,he,write,Function.update_of_ne h]

theorem term_average (S : Chosen I n) (R : Rows I n k) (g : Binary n)
    (i : I) (j : Fin n) (h : (i,j) ∉ S) :
    (𝔼 v : Shift k, term D a (insert (i,j) S) (write R i j v) g i) = term D a S R g i := by
  by_cases hh : settled (insert (i,j) S) i g
  · by_cases hb : settled S i g
    · have hz : g j = 0 := by_contra fun hn => h (hb j hn)
      simp only [term,ite_eq_left hh,ite_eq_left hb,write,Function.update_self,
        matrix_update_zero _ _ _ _ hz,Fintype.expect_const]
    · have hg : g j ≠ 0 := by
        intro hz
        apply hb
        intro t ht
        exact (mem_insert.mp (hh t ht)).resolve_left (fun he => ht ((Prod.mk.inj he).2 ▸ hz))
      simp only [term,ite_eq_left hh,ite_eq_right hb,write,Function.update_self]
      exact matrix_update_fresh D a _ _ _ hg
  · have hb : ¬settled S i g := fun h' => hh (fun t ht => mem_insert_of_mem (h' t ht))
    simp only [term,ite_eq_right hh,ite_eq_right hb,Fintype.expect_const]

variable [Fintype I]

theorem estimate_update (S : Chosen I n) (R : Rows I n k)
    (i : I) (j : Fin n) (h : (i,j) ∉ S) :
    (𝔼 v : Shift k, estimate D a (insert (i,j) S) (write R i j v)) = estimate D a S R := by
  unfold estimate
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro g _
  let f (v : Shift k) := term D a (insert (i,j) S) (write R i j v) g
  let q := term D a S R g
  have he (v : Shift k) : (∏ y, f v y) = f v i * (∏ y ∈ univ.erase i, q y) := by
    rw [←mul_prod_erase univ (f v) (mem_univ i)]
    exact congrArg (f v i * ·) (prod_congr rfl fun b hb =>
      term_other D a S R g i j v (mem_erase.mp hb).1)
  change (𝔼 v : Shift k, a ^ weight g * ∏ y, f v y) = a ^ weight g * ∏ y, q y
  rw [←mul_expect,avg_congr he,←expect_mul,show (𝔼 v, f v i) = q i from term_average D a S R g i j h,
    mul_prod_erase univ q (mem_univ i)]

end Word3.Orbit.Shifts

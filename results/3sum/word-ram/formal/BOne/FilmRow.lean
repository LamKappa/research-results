import OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile.Pairing

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Coefficient form of the vanishing-order coordinate change.
No assertion of a basis change is needed. We give the local matrices
and show directly how each row acts under the substitution. -/
open Polynomial

variable {K : Type} [Field K] {n m : ℕ}
structure Row (n m : ℕ) where
  p : ℕ
  q : ℕ
  k : ℕ
  x : p+k < n
  y : q+k < m

def Row.degree (r : Row n m) := r.p + r.q

def Row.poly (r : Row n m) (K : Type) [Field K] : K[X] :=
  X^r.q * (X-1)^r.k

def Row.localMap (r : Row n m) (K : Type) [Field K] (i : Fin n × Fin m) : K :=
  if i.1.val + i.2.val = r.degree + r.k then (r.poly K).coeff i.2 else 0

theorem Row.support (r : Row n m) {j : ℕ} (hj : (r.poly K).coeff j ≠ 0) :
    r.q ≤ j ∧ j ≤ r.q+r.k := by
  have h : (X-1:K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
  rw [poly,coeff_X_pow_mul'] at hj
  split at hj
  · rename_i hq
    have ht := le_natDegree_of_ne_zero hj
    rw [natDegree_pow,h] at ht
    omega
  exact False.elim (hj rfl)

theorem Row.degree_bound (r : Row n m) (K : Type) [Field K] :
    (r.poly K).natDegree < m := by
  have h : (X-1:K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
  apply lt_of_le_of_lt (natDegree_mul_le (p:=X^r.q) (q:=(X-1:K[X])^r.k))
  rw [natDegree_X_pow,natDegree_pow,h,mul_one]
  exact r.y

theorem Row.at (r : Row n m) (K : Type) [Field K] (j : Fin m) :
    ∑ i : Fin n, r.localMap K (i,j) = (r.poly K).coeff j := by
  by_cases hz : (r.poly K).coeff j = 0
  · simp [localMap,hz]
  obtain ⟨hq,hj⟩ := r.support hz
  have := r.x
  unfold localMap degree
  let u : Fin n := ⟨r.p+r.q+r.k-j.val,by omega⟩
  rw [Fintype.sum_eq_single u]
  · exact ite_eq_left (by dsimp [u];omega)
  intro i hi
  apply ite_eq_right
  intro he
  change i.val+j.val = r.p+r.q+r.k at he
  exact hi (Fin.ext (by change i.val = r.p+r.q+r.k-j.val;omega))

theorem Row.transform (r : Row n m) (K : Type) [Field K] :
    (∑ i : Fin n × Fin m, C (r.localMap K i) * (X+1:K[X])^i.2.val)
      = (X+1)^r.q * X^r.k := by
  have he := congrArg (fun p : K[X] => p.comp (X+1))
    ((r.poly K).as_sum_range_C_mul_X_pow' (r.degree_bound K))
  change (r.poly K).comp _ = Polynomial.comp _ _ at he
  rw [Polynomial.sum_comp] at he
  simp only [mul_comp,pow_comp,C_comp,X_comp] at he
  conv_lhs at he =>
    rw [poly,mul_comp,pow_comp,X_comp,pow_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right]
  rw [Fintype.sum_prod_type,Finset.sum_comm,he]
  simp only [←sum_mul,←map_sum,r.at]
  rw [←Fin.sum_univ_eq_sum_range]

theorem Row.hit (r : Row n m) {i : Fin n × Fin m} (h : r.localMap K i ≠ 0) :
    i.1.val + i.2.val = r.degree + r.k := by
  unfold localMap at h
  exact of_not_not (fun hn => h (ite_eq_right hn))

theorem Row.exists (d k : ℕ) (x : k < n) (y : k < m) (w : d+2*k+1 < n+m) :
    ∃ r : Row n m, r.degree = d ∧ r.k = k := by
  refine ⟨⟨min d (n-k-1),d-(n-k-1),k,by omega,by omega⟩,?_,rfl⟩
  dsimp [degree]
  omega

end BOne.Filtration

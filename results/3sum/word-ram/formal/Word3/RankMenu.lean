import Word3.RankUniform
import Mathlib.Algebra.Polynomial.Roots

/-!
Finite-field rows and their exact frequency bound. The menu index
is a pair (u,v); the coefficients are ρ(v u^i) in the prime field.
-/

namespace Word3.Rank
open Finset Polynomial

variable {p d K : ℕ} [hp : Fact p.Prime]
variable {E I : Type} [Field E] [Algebra (ZMod p) E]

def evalDigits (u : E) : Dig p d →ₗ[ZMod p] E where
  toFun x := ∑ i, x i • (u ^ i.val)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [smul_sum,mul_smul]

def polynomialRows (ρ : E →ₗ[ZMod p] ZMod p) (uv : E × E) : Row p d :=
  ρ.comp ((LinearMap.mulLeft (ZMod p) uv.2).comp (evalDigits uv.1))

theorem polynomialRows_apply (ρ : E →ₗ[ZMod p] ZMod p) (uv : E × E) (x : Dig p d) :
    polynomialRows ρ uv x = ∑ i, x i * ρ (uv.2 * uv.1 ^ i.val) := by
  change ρ (uv.2 * ∑ i, x i • (uv.1 ^ i.val)) = _
  simp [mul_sum]

noncomputable def digitPolynomial (E : Type) [Field E] [Algebra (ZMod p) E]
    (x : Dig p d) : E[X] :=
  ∑ i : Fin d, monomial i.val (algebraMap (ZMod p) E (x i))

theorem digitPolynomial_coeff (x : Dig p d) (i : Fin d) :
    (digitPolynomial E x).coeff i.val = algebraMap (ZMod p) E (x i) := by
  unfold digitPolynomial
  rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  exact (coeff_monomial.trans (ite_eq_right fun h => hj (Fin.ext h)))

theorem digitPolynomial_ne {x : Dig p d} (hx : x ≠ 0) : digitPolynomial E x ≠ 0 := by
  intro h
  apply hx
  funext i
  apply (algebraMap (ZMod p) E).injective
  rw [← digitPolynomial_coeff, h]
  simp

theorem digitPolynomial_degree (x : Dig p d) : (digitPolynomial E x).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans i.isLt.le

theorem digitPolynomial_eval (u : E) (x : Dig p d) :
    (digitPolynomial E x).eval u = evalDigits u x := by
  simp only [digitPolynomial, eval_finsetSum, eval_monomial, evalDigits,
    LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def]

variable [Fintype E]

theorem vanishing_count [DecidableEq E] {x : Dig p d} (hx : x ≠ 0) :
    (univ.filter fun u : E => evalDigits u x = 0).card ≤ d := by
  apply le_trans _ (digitPolynomial_degree (E := E) x)
  apply Polynomial.card_le_degree_of_subset_roots
  intro u hu
  rw [mem_roots (digitPolynomial_ne hx), IsRoot.def, digitPolynomial_eval]
  exact (mem_filter.mp hu).2

variable [Fintype I] [DecidableEq I]

open scoped Classical in
noncomputable def badEvaluations (E : Type) [Field E] [Algebra (ZMod p) E]
    [Fintype E] (x : I → Dig p d) : Finset E :=
  univ.filter fun u : E => ¬LinearIndependent (ZMod p) ((evalDigits u) ∘ x)

theorem bad_count {x : I → Dig p d} (hx : LinearIndependent (ZMod p) x) :
    (badEvaluations E x).card ≤ p ^ Fintype.card I * d := by
  classical
  let choices := (univ : Finset (I → ZMod p)).erase 0
  let w (c : I → ZMod p) := ∑ i, c i • x i
  let bad (c : I → ZMod p) := univ.filter fun u : E => evalDigits u (w c) = 0
  have sub : badEvaluations E x ⊆ choices.biUnion bad := by
    intro u hu
    have hn := (mem_filter.mp hu).2
    rw [Fintype.linearIndependent_iff] at hn
    push Not at hn
    obtain ⟨c, hc, i, hi⟩ := hn
    have hne : c ≠ 0 := fun he => hi (congrFun he i)
    exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨hne,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, by simpa [w,map_sum] using hc⟩⟩
  have hbad (c) (hc : c ∈ choices) : (bad c).card ≤ d := by
    apply vanishing_count
    intro hz
    exact (mem_erase.mp hc).1 (funext (Fintype.linearIndependent_iff.mp hx c hz))
  calc
    _ ≤ (choices.biUnion bad).card := card_le_card sub
    _ ≤ ∑ c ∈ choices, (bad c).card := card_biUnion_le
    _ ≤ choices.card * d := by
      simpa using sum_le_card_nsmul choices (fun c => (bad c).card) d hbad
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_univ _).trans (by
      rw [Fintype.card_fun,ZMod.card]))

theorem bad_scaled {x : I → Dig p d} (hx : LinearIndependent (ZMod p) x)
    (hI : Fintype.card I ≤ K) (hE : p ^ (2*K) * d ≤ Fintype.card E) :
    (badEvaluations E x).card * p ^ Fintype.card I ≤ Fintype.card E := by
  apply le_trans _ hE
  calc
    _ ≤ (p ^ Fintype.card I * d) * p ^ Fintype.card I :=
      Nat.mul_le_mul_right _ (bad_count hx)
    _ = p ^ (2*Fintype.card I) * d := by rw [mul_right_comm, ← pow_add, two_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.out.pos (by omega))

omit [Fintype I] [DecidableEq I] in
theorem polynomialRows_balanced {ρ : E →ₗ[ZMod p] ZMod p}
    (hρ : ∃ r, ρ r ≠ 0) (hE : p ^ (2*K) * d ≤ Fintype.card E) :
    Balanced (polynomialRows (d := d) ρ) K := by
  classical
  intro I _ _ x hI hx t
  let N := Fintype.card E
  let m := p ^ Fintype.card I
  let hits (u : E) := (univ.filter fun v : E => probe ρ (evalDigits u ∘ x) v = t).card
  let bad := badEvaluations E x
  have he : (univ.filter fun uv =>
        (polynomialRows ρ uv : Dig p d → ZMod p) ∘ x = t).card =
      ∑ u : E, hits u := by
    rw [card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    unfold hits
    rw [card_filter]
    rfl
  have upper (u : E) : hits u * m ≤ N + (if u ∈ bad then N*m else 0) := by
    by_cases hu : u ∈ bad
    · rw [ite_eq_left hu]
      exact (Nat.mul_le_mul_right _ (card_le_univ _)).trans (Nat.le_add_left _ _)
    rw [ite_eq_right hu,add_zero]
    have good : LinearIndependent (ZMod p) (evalDigits u ∘ x) := by
      by_contra h
      exact hu (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (probe_uniform hρ good t).le
  have hs : bad.card * m ≤ N := bad_scaled hx hI hE
  rw [he,Fintype.card_prod,sum_mul]
  calc
    _ ≤ ∑ u : E, (N + (if u ∈ bad then N*m else 0)) := sum_le_sum fun u _ => upper u
    _ = N*N + N*(bad.card*m) := by
      rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), card_univ,
        ← sum_filter, filter_mem_eq_inter,univ_inter, sum_const_nat (fun _ _ => rfl)]
      unfold N
      ring
    _ ≤ N*N + N*N := Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _
    _ = _ := (two_mul _).symm

end Word3.Rank

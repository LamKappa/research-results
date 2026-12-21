import Word3.OrbitGreedy

/-!
Explicit integer size of the conditional selection scores. These bounds
apply also to partially filled matrices, hence to every tried coefficient.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit.Shifts
open Finset
open scoped Classical

variable {G I : Type*} [Fintype G] [Fintype I] {k n : ℕ}
  (D : Design G k) (b : Bool)

def width (G : Type*) [Fintype G] (k : ℕ) := 209216*k + 4*Fintype.card G

theorem choices (k : ℕ) : Fintype.card (Shift k) = 2^(169888*k) := by
  rw [Fintype.card_prod,binary_card,binary_card,←pow_add,show 130560*k+39328*k=169888*k by ring]

theorem component_bound (s : Shift k) :
    component D b s ≤ 2 ^ (39328*k + 4*Fintype.card G) := by
  refine (sum_le_card_nsmul univ _ _ (fun _ _ => value_upper b (count_le D s _))).trans_eq ?_
  rw [card_univ,binary_card,smul_eq_mul,pow_add]

theorem prior_bound : prior D b ≤ 2 ^ width G k := by
  refine (sum_le_card_nsmul univ _ _ (fun _ _ => component_bound D b _)).trans_eq ?_
  rw [card_univ,choices,smul_eq_mul,← pow_add,width]
  congr 1
  ring

theorem resolved_bound (s : Shift k) : resolved D b s ≤ 2 ^ width G k := by
  unfold resolved
  rw [choices]
  refine (Nat.mul_le_mul_left _ (component_bound D b s)).trans_eq ?_
  rw [← pow_add,width]
  congr 1
  ring

omit [Fintype I] in
theorem termNat_bound (S : Chosen I n) (R : Rows I n k) (g : Binary n) (i : I) :
    termNat D b S R g i ≤ 2 ^ width G k := by
  unfold termNat
  split
  · exact resolved_bound D b _
  · exact prior_bound D b

theorem estimateNat_bound (S : Chosen I n) (R : Rows I n k) :
    estimateNat D b S R ≤ 2 ^ (2*n + width G k * Fintype.card I) := by
  have hh (g : Binary n) (_ : g ∈ univ.erase (0:Binary n)) :
      value b n (weight g) * (∏ i, termNat D b S R g i) ≤ 2^n * (2^width G k)^Fintype.card I := by
    refine Nat.mul_le_mul (value_upper b (weight_le g)) ?_
    rw [←card_univ,←prod_const]
    exact prod_le_prod (fun i _ => termNat_bound D b S R g i)
  apply (sum_le_card_nsmul _ _ _ hh).trans
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (card_le_univ _)).trans_eq ?_
  rw [binary_card,←pow_mul,←pow_add,←pow_add]
  congr 1
  ring

theorem scoreNat_bound (S : Chosen I n) (R : Rows I n k) :
    scoreNat D S R ≤ 2 ^ (1 + 2*n + 2 * width G k * Fintype.card I) := by
  have h (b : Bool) : estimateNat D b S R * (prior D (!b))^Fintype.card I ≤
      2 ^ (2*n + 2 * width G k * Fintype.card I) := by
    refine (Nat.mul_le_mul (estimateNat_bound D b S R)
      (Nat.pow_le_pow_left (prior_bound D (!b)) (Fintype.card I))).trans_eq ?_
    rw [←pow_mul,←pow_add]
    congr 1
    ring
  refine (Nat.add_le_add (h false) (h true)).trans_eq ?_
  rw [←two_mul,←pow_succ']
  congr 1
  ring

theorem trial_bound [DecidableEq I] (S : Chosen I n) (R : Rows I n k)
    (i : I) (j : Fin n) (v : Shift k) (hN : Fintype.card G = 192632*k) :
    trial D S R i j v ≤ 2 ^ (1 + 2*n + 1959488*k * Fintype.card I) := by
  apply (scoreNat_bound D (insert (i,j) S) (write R i j v)).trans_eq
  unfold width
  rw [hN]
  congr 1
  ring

end Word3.Orbit.Shifts

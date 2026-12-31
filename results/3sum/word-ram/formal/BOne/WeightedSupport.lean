import BOne.Shell
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Fintype.Card

/-! A simultaneous bound for all active displacements, charged by any
nonnegative integer function on a single block. No counting by pairs of
members of a coset is used. -/
namespace BOne.Shell
open Finset
set_option autoImplicit false
variable {J s b : ℕ}

private theorem abs_step (j i : Level J) : (step j i).natAbs ≤ 1 := by
  unfold step
  split <;> split <;> decide

private theorem term_size (i j : Shape J s) : (term j i).natAbs ≤ 1 := by
  unfold term
  rw [show Int.natAbs (∏ k, step (j k) (i k)) = ∏ k, Int.natAbs (step (j k) (i k)) from
    map_prod Int.natAbsHom _ _]
  calc
    _ ≤ ∏ _ : Fin s, (1 : ℕ) := prod_le_prod (fun _ _ => abs_step _ _)
    _ = 1 := by simp

private theorem abs_sum {I : Type} [Fintype I] (f : I → ℤ) (B : ℕ)
    (h : ∀ i, (f i).natAbs ≤ B) :
    (∑ i, f i).natAbs ≤ Fintype.card I * B := by
  have bound (w : Finset I) : (∑ i ∈ w, f i).natAbs ≤ w.card * B := by
    classical
    induction w using Finset.induction_on with
    | empty => simp
    | @insert a w ha ih =>
      rw [sum_insert ha,card_insert_of_notMem ha,add_mul,one_mul,add_comm _ B]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h a) ih)
  simpa using bound univ

theorem coeff_size (i : Shape J s) : (coeff b i).natAbs ≤ (J+1)^s := by
  have h := abs_sum (fun j => if reduced j < b then term j i else 0) 1 (by
    intro j
    split
    · exact term_size _ _
    · decide)
  simpa [coeff,Shape,Level,Fintype.card_fun] using h

theorem cell_flag (a i : Shape J s) :
    cell a i = if ∀ k, a k ≤ i k then 1 else 0 := by
  by_cases h : ∀ k, a k ≤ i k
  · simp [cell,inc,h]
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

theorem kernel_size (a : Shape J s) : (kernel b a).natAbs ≤ (J+1)^(2*s) := by
  have h := abs_sum (fun i => coeff b i * cell a i) ((J+1)^s) (by
    intro i
    rw [cell_flag]
    split
    · rw [mul_one]; exact coeff_size i
    · simp)
  rw [two_mul,pow_add]
  simpa [kernel,Shape,Level,Fintype.card_fun] using h

/-- The value of layer zero recognizes precisely the group identity. -/
structure Depth (G : Type) [Zero G] (J : ℕ) where
  rank : G → Level J
  atZero : ∀ x, (rank x).val = 0 ↔ x = 0

namespace Depth
variable {G : Type} [Zero G] (L : Depth G J)
def value (b : ℕ) (d : Fin s → G) := kernel b (L.rank ∘ d)

theorem zero (hb : 0 < b) : L.value b (0 : Fin s → G) = 1 := by
  have hz : L.rank ∘ (0 : Fin s → G) = (fun _ => 0) := by
    ext k
    exact (L.atZero _).mpr rfl
  rw [value,hz,diagonal hb]

theorem support {d : Fin s → G} (hd : d ≠ 0) (hv : L.value b d ≠ 0) :
    b ≤ ∑ k, mass (L.rank (d k)) := by
  apply active (a := L.rank ∘ d) _ hv
  by_contra! h
  exact hd (funext fun k => (L.atZero _).mp (h k))

variable [Fintype G] [DecidableEq G]
def live (b s : ℕ) : Finset (Fin s → G) := univ.filter fun d => d ≠ 0 ∧ L.value b d ≠ 0
def priced (q : ℕ) (A : G → ℕ) := ∑ x, q^mass (L.rank x) * A x

theorem support_bound (b s : ℕ) {q : ℕ} (hq : 0 < q) (A : G → ℕ) :
    q^b * (∑ d ∈ L.live b s, ∏ k, A (d k)) ≤ (L.priced q A)^s := by
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ L.live b s, ∏ k, (q ^ mass (L.rank (d k)) * A (d k)) := by
      refine sum_le_sum fun d hd => ?_
      rw [prod_mul_distrib,prod_pow_eq_pow_sum]
      obtain ⟨h0,h1⟩ := (mem_filter.mp hd).2
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (L.support h0 h1))
    _ ≤ ∑ d : Fin s → G, ∏ k, (q ^ mass (L.rank (d k)) * A (d k)) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = (L.priced q A)^s := by
      rw [← Fintype.prod_sum (fun (_ : Fin s) (x : G) => q ^ mass (L.rank x) * A x)]
      simp [priced]

theorem card_bound (b s : ℕ) {q : ℕ} (hq : 0 < q) :
    q^b * (L.live b s).card ≤ (L.priced q fun _ => 1)^s := by
  simpa using L.support_bound b s hq (fun _ => 1)

end Depth
end BOne.Shell

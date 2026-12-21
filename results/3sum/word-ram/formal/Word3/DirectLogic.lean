import Word3.Tape
import Word3.Select
import Word3.ZeroBounds

/-! Correctness of the finite fallback. These counters use positions
directly and do not share any result or buffer with earlier passes. -/
namespace Word3.Direct
open Grouped
variable {x : Instance} {n κ h i j : ℕ}

abbrev Pair (x : Instance) := Fin x.a × Fin x.b

def hits (x : Instance) (k : Fin x.c) (i j : ℕ) : Finset (Pair x) :=
  Finset.univ.filter fun p => x.A p.1+x.B p.2=x.C k ∧
    (i < p.1.val ∨ (i = p.1.val ∧ j ≤ p.2.val))

theorem mem {p : Pair x} {k : Fin x.c} :
    p ∈ hits x k i j ↔ x.A p.1+x.B p.2=x.C k ∧
      (i < p.1.val ∨ (i = p.1.val ∧ j ≤ p.2.val)) := by simp [hits]

theorem empty (k : Fin x.c) : hits x k x.a 0 = ∅ := by
  ext p
  simp only [mem,Finset.notMem_empty,iff_false]
  omega

theorem wrap (k : Fin x.c) (i : ℕ) : hits x k i x.b = hits x k (i+1) 0 := by
  ext p
  simp only [mem]
  apply and_congr Iff.rfl
  omega

theorem step (k : Fin x.c) (i : Fin x.a) (j : Fin x.b) :
    hits x k i.val j.val =
    if x.A i + x.B j = x.C k then insert (i,j) (hits x k i.val (j.val+1))
      else hits x k i.val (j.val+1) := by
  ext p
  by_cases e : p = (i,j)
  · subst p
    split <;> simp_all [mem]
  · have ne : p.1.val ≠ i.val ∨ p.2.val ≠ j.val := by
      by_contra! h
      exact e (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    split <;> simp only [Finset.mem_insert,e,false_or,mem] <;>
      apply and_congr Iff.rfl <;> omega

theorem fresh (k : Fin x.c) (i : Fin x.a) (j : Fin x.b) :
    (i,j) ∉ hits x k i.val (j.val+1) := by simp [mem]

theorem whole (k : Fin x.c) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) :
    ∑ p ∈ hits x k 0 0, f p.1 * g p.2 = joined x (x.C k) f g := by
  rw [joined_eq,original,hits,Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : 0 < i.val ∨ 0 = i.val ∧ 0 ≤ j.val := by omega
  simp only [h,and_true]

def score (x : Instance) (s : Finset (Pair x)) := ∑ p ∈ s, x.f p.1 * x.g p.2

theorem count (k : Fin x.c) :
    ((hits x k 0 0).card : ℤ) = (x.pairs k).length := by
  simpa using (whole k (fun _ => 1) (fun _ => 1)).trans (position_count x k)

theorem weight (k : Fin x.c) : score x (hits x k 0 0) = x.weighted k :=
  (whole k x.f x.g).trans (position_weight x k)

theorem count_le (hx : Admissible x n κ h) (s : Finset (Pair x)) : s.card ≤ n^2 := by
  rw [sq]
  exact (Finset.card_le_univ s).trans (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul hx.lengthA hx.lengthB)

theorem prod_le (hx : Admissible x n κ h) (i : Fin x.a) (j : Fin x.b) :
    (x.f i*x.g j).natAbs ≤ (n+2)^h*(n+2)^h := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (hx.weightsA _) (hx.weightsB _)

theorem weight_le (hx : Admissible x n κ h) (s : Finset (Pair x)) :
    (score x s).natAbs ≤ n^2*((n+2)^h*(n+2)^h) :=
  (Word3.Zero.sum_bound (fun p _ => prod_le hx p.1 p.2)).trans
    (Nat.mul_le_mul_right _ (count_le hx s))

end Word3.Direct

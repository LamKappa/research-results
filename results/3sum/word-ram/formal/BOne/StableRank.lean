import BOne.RoundRobin
import Word3.SeriesBlock
import Mathlib.Order.Interval.Finset.Fin

/-! Stable sorting of a logarithmic list. The comparison of equal
letters falls back on the original position. Both the permutation
and its inverse are paid by direct sums over the actual positions. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace BOne.Round
open Word3 Word3.Ram Finset
variable {n r : ℕ} (f : Fin n → Fin r)

abbrev before (i j : Fin n) := f i < f j ∨ (f i = f j ∧ i < j)

theorem increasing {i j : Fin n} (h : i < j) :
    before f (Tuple.sort f i) (Tuple.sort f j) := by
  obtain ⟨t,g⟩ := (Tuple.eq_sort_iff (f:=f) (σ:=Tuple.sort f)).mp rfl
  exact (t h.le).eq_or_lt.elim (fun e => .inr ⟨e,g _ _ h e⟩) Or.inl

theorem sorted_lt (i j : Fin n) :
    before f (Tuple.sort f i) (Tuple.sort f j) ↔ i < j := by
  refine ⟨fun a => ?_,increasing f⟩
  rcases lt_trichotomy i j with e|e|e
  · exact e
  · subst j;simp [before] at a
  · have b := increasing f e
    unfold before at a b
    omega

theorem rank_address (j : Fin n) :
    (∑ i, boolNat (before f i j)) = ((Tuple.sort f).symm j).val := by
  rw [←Equiv.sum_comp (Tuple.sort f)]
  have h (i : Fin n) : boolNat (before f (Tuple.sort f i) j) =
      if i < (Tuple.sort f).symm j then 1 else 0 := by
    have v := sorted_lt f i ((Tuple.sort f).symm j)
    rw [Equiv.apply_symm_apply] at v
    simp [boolNat,v]
  simp_rw [h]
  rw [←sum_filter]
  have b : univ.filter (fun i => i < (Tuple.sort f).symm j) = Iio ((Tuple.sort f).symm j) :=
    by ext;simp
  rw [b,sum_const,Fin.card_Iio,smul_eq_mul,mul_one]

theorem sorted_address (i : Fin n) :
    (∑ j, if ((Tuple.sort f).symm j).val = i.val then j.val else 0) =
      (Tuple.sort f i).val := by
  rw [←Equiv.sum_comp (Tuple.sort f)]
  simp [←Fin.ext_iff]

end BOne.Round

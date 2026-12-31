import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Ring

/-!
B1 §3.3. Two cancellations of the integer-coefficient box transform.
Level zero is finest. Level J is coarsest. Positive thresholds include
the all-top row, as in the large-size case of the construction.
-/
namespace BOne.Shell
open Finset
set_option autoImplicit false
variable {J s : ℕ}

abbrev Level (J : ℕ) := Fin (J+1)
abbrev Shape (J s : ℕ) := Fin s → Level J
def gap (i : Level J) := J-i.val
def degree (i : Shape J s) := ∑ k, gap (i k)
def reduced (j : Shape J s) := ∑ k, (gap (j k) - 1)
def step (j i : Level J) : ℤ :=
  (if i = j then 1 else 0) - (if i.val = j.val + 1 then 1 else 0)
def term (j i : Shape J s) : ℤ := ∏ k, step (j k) (i k)
def coeff (b : ℕ) (i : Shape J s) : ℤ :=
  ∑ j : Shape J s, if reduced j < b then term j i else 0

private theorem col (i : Level J) :
    ∑ j : Level J, step j i = if i.val = 0 then (1:ℤ) else 0 := by
  unfold step
  rw [sum_sub_distrib]
  by_cases hi : i.val = 0
  · simp [hi]
  · let t : Level J := ⟨i.val - 1,by omega⟩
    have ht (j : Level J) : i.val = j.val + 1 ↔ j = t := by
      rw [Fin.ext_iff]; dsimp [t]; omega
    simp [ht,hi]

theorem full (i : Shape J s) :
    ∑ j : Shape J s, term j i = ∏ k, (if (i k).val = 0 then (1:ℤ) else 0) := by
  unfold term
  rw [← Fintype.prod_sum (fun k a => step a (i k))]
  simp_rw [col]

private theorem step_gap {j i : Level J} (h : step j i ≠ 0) :
    gap j - 1 ≤ gap i ∧ gap i ≤ gap j - 1 + 1 := by
  by_cases he : i = j
  · subst i;omega
  have hp : i.val = j.val + 1 := by
    by_contra hn
    simp [step,he,hn] at h
  unfold gap; omega

theorem band {j i : Shape J s} (h : term j i ≠ 0) :
    reduced j ≤ degree i ∧ degree i ≤ reduced j + s := by
  have each (k : Fin s) := step_gap (i:=i k) (j:=j k) (by
    intro hk;exact h (prod_eq_zero (mem_univ k) hk))
  refine ⟨sum_le_sum fun k _ => (each k).1,?_⟩
  have le := sum_le_sum (s:=univ) fun k _ => (each k).2
  simpa [degree,reduced,sum_add_distrib] using le

theorem coeff_low {b : ℕ} (hb : b ≤ J*s) {i : Shape J s} (hi : degree i < b) :
    coeff b i = 0 := by
  have e : coeff b i = ∑ j : Shape J s, term j i := by
    refine sum_congr rfl fun j _ => ?_
    split
    · rfl
    · by_contra hn
      have := (band (Ne.symm hn)).1
      omega
  rw [e,full]
  by_cases h0 : ∀ k, (i k).val = 0
  · have h : degree i = J*s := by simp [degree,gap,h0,Nat.mul_comm]
    omega
  · obtain ⟨k,hk⟩ := not_forall.mp h0
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

theorem coeff_high {b : ℕ} {i : Shape J s} (hi : b+s ≤ degree i) :
    coeff b i = 0 := by
  refine sum_eq_zero fun j _ => ?_
  split
  · by_contra hn
    have := (band hn).2
    omega
  · rfl

theorem layer_band {b : ℕ} (hb : b ≤ J*s) {i : Shape J s} (h : coeff b i ≠ 0) :
    b ≤ degree i ∧ degree i < b+s :=
  ⟨le_of_not_gt (fun hi => h (coeff_low hb hi)),lt_of_not_ge (fun hi => h (coeff_high hi))⟩

/-- First layer containing a displacement. -/
def inc (r i : Level J) : ℤ := if r ≤ i then 1 else 0
def cell (a i : Shape J s) : ℤ := ∏ k, inc (a k) (i k)
def kernel (b : ℕ) (a : Shape J s) : ℤ := ∑ i, coeff b i * cell a i
def row (r j : Level J) : ℤ := ∑ i, step j i * inc r i
def mass (r : Level J) := if r.val = 0 then 0 else gap r
def weight (a : Shape J s) := ∑ k, mass (a k)

private theorem row_outside {r j : Level J} (h : mass r < gap j - 1) :
    row r j = 0 := by
  have hj : j.val + 1 < J+1 := by unfold gap at h;omega
  let t : Level J := ⟨j.val+1,hj⟩
  have ht (i : Level J) : i.val = j.val + 1 ↔ i = t := by rw [Fin.ext_iff]
  have htt : r ≤ j ↔ r ≤ t := by
    rw [Fin.le_def,Fin.le_def];dsimp [t];unfold mass gap at h;split at h <;> omega
  unfold row step
  simp only [sub_mul,sum_sub_distrib,ht,ite_mul,one_mul,zero_mul,
    Fintype.sum_ite_eq']
  simp [inc,htt]

theorem transpose (b : ℕ) (a : Shape J s) :
    kernel b a = ∑ j : Shape J s, if reduced j < b then ∏ k, row (a k) (j k) else 0 := by
  unfold kernel coeff
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : reduced j < b
  · simp only [h,ite_true,term,cell,← prod_mul_distrib,row,Fintype.prod_sum]
  · simp [h]

private theorem whole_row (r : Level J) :
    ∑ j, row r j = if r.val = 0 then (1:ℤ) else 0 := by
  unfold row
  rw [sum_comm]
  simp_rw [← sum_mul,col]
  have hr (i : Level J) : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff];rfl
  simp only [hr,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq']
  simp only [inc,Fin.le_def,Fin.val_zero,Nat.le_zero,hr]

theorem diagonal_under {b : ℕ} {a : Shape J s} (ha : weight a < b) :
    kernel b a = ∏ k, if (a k).val = 0 then (1:ℤ) else 0 := by
  rw [transpose]
  have e : (∑ j : Shape J s, ∏ k, row (a k) (j k)) =
       ∏ k, if (a k).val = 0 then (1:ℤ) else 0 := by
    rw [← Fintype.prod_sum (fun k v => row (a k) v)]
    simp_rw [whole_row]
  refine Eq.trans (sum_congr rfl ?_) e
  intro j _
  split
  · rfl
  · symm
    by_cases h : ∀ k, gap (j k) - 1 ≤ mass (a k)
    · have hj : reduced j ≤ weight a := sum_le_sum fun k _ => h k
      omega
    · obtain ⟨k,hk⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ k) (row_outside (lt_of_not_ge hk))

theorem diagonal {b : ℕ} (hb : 0 < b) :
    kernel b (fun _ : Fin s => (0 : Level J)) = 1 := by
  rw [diagonal_under (by simpa [weight,mass] using hb)]
  simp

theorem active {a : Shape J s} {b : ℕ} (nz : ∃ k, (a k).val ≠ 0) (h : kernel b a ≠ 0) :
    b ≤ weight a := by
  by_contra! hn
  obtain ⟨k,hk⟩ := nz
  exact h ((diagonal_under hn).trans (prod_eq_zero (mem_univ k) (ite_eq_right hk)))

end BOne.Shell

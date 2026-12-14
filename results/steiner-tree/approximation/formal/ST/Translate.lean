import ST.Sound
import ST.BankCheck

/-! The only arithmetic interface of the kernel proof is the table of
linear forms. Every coordinate is interpreted as a nonnegative real. -/
namespace ST.Kernel
open Local

theorem row_verified (r : ℕ) (hr : r < 800) : rowOK r := by
  have h := List.all_eq_true.mp all_chunks (r/25) (List.mem_range.mpr (by omega))
  have h' := List.all_eq_true.mp h (r%25) (List.mem_range.mpr (by omega))
  rwa [show 25*(r/25)+r%25 = r from Nat.div_add_mod _ _] at h'

theorem cell_verified (r : ℕ) (hr : r < 800) (i : ℕ) (hi : i < 48) :
    digit (packet.bank r) (i+1) ≤ 2*bias ∧
    (digit (packet.bank r) (i+1) : ℝ) - bias =
      (Local.den:ℝ) * (col r i : ℝ) := by
  have ok := row_verified r hr
  rw [rowOK,Bool.and_eq_true] at ok
  have hv := ok.2
  have e := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
  simp only [cellOK,Bool.and_eq_true,decide_eq_true_eq] at e
  change digit (bank r) (i+1) ≤ 2*bias ∧
    (digit (bank r) (i+1) : ℝ) - bias = (Local.den:ℝ) * (col r i : ℝ)
  rw [digit,show radix = 2^92 by decide,←pow_mul]
  refine ⟨e.1,?_⟩
  have c := congrArg (fun q : ℚ => (q:ℝ)) e.2
  push_cast at c
  exact c

theorem target_entry (i : ℕ) (hi : i < 48) :
    scale*(2*bias)+digit packet.offset (i+1) < radix ∧
    packet.mask.testBit (91 + 92*(i+1)) ∧
    ((high:ℝ) - (scale:ℝ)*bias - digit packet.offset (i+1)) =
       (Local.den:ℝ) * 1000 * (rhs i:ℝ) := by
  have e := List.all_eq_true.mp target_verified i (List.mem_range.mpr hi)
  simp only [targetOK,Bool.and_eq_true,decide_eq_true_eq] at e
  rw [digit,show radix^(i+1) = 2^(92*(i+1)) by rw [pow_mul]; rfl]
  refine ⟨e.1.1,e.1.2,?_⟩
  have t := congrArg (fun k : ℤ => (k:ℝ)) e.2
  push_cast at t
  exact t

theorem packet_safe : Safe packet := by
  constructor
  · intro i hi
    cases i with
    | zero => rw [digit_zero];exact offset_verified
    | succ j => exact (target_entry j hi).1
  · exact fun i hi => (target_entry i hi).2.1

noncomputable def line (x : ℕ → ℝ) (r : ℕ) :=
  ∑ i ∈ Finset.range 48, (col r i : ℝ)*x i

theorem bound_of_line {x : ℕ → ℝ} {r : ℕ} (hr : r < 800) (hl : line x r ≤ 0) :
    Bound x 1 (packet.bank r) := by
  have t : digit (packet.bank r) 0 = 1 := by
    rw [digit_zero]
    have ok := row_verified r hr
    rw [rowOK,Bool.and_eq_true] at ok
    exact of_decide_eq_true ok.1
  refine ⟨t,?_,?_⟩
  · intro i hi
    rw [one_mul]
    cases i with
    | zero => rw [t]; decide
    | succ j => exact (cell_verified r hr j hi).1
  rw [Nat.cast_one,one_mul,←sub_nonpos,amount,sumInput,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg (α := ℝ) Local.den) hl)
  rw [line,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←sub_mul, (cell_verified r hr _ (Finset.mem_range.mp hi)).2,mul_assoc]

theorem real_goal {x : ℕ → ℝ} (h : Conclusion packet x) :
    ∑ i ∈ Finset.range 48, (rhs i : ℝ)*x i ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (show 0 < (Local.den:ℝ)*1000 by unfold Local.den; norm_num)
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [(target_entry i (Finset.mem_range.mp hi)).2.2,mul_assoc]

set_option maxRecDepth 5000 in
set_option exponentiation.threshold 1000 in
theorem enabled_of_line {x : ℕ → ℝ} (h : ∀ i < 31, line x i ≤ 0) :
    Enabled packet start x := by
  intro i hi
  have hx : i < 800 := by
    by_contra! hle
    have e : start < 2^i := lt_of_lt_of_le (by decide : start < 2^800)
      (Nat.pow_le_pow_right (by decide) hle)
    exact Bool.noConfusion (hi.symm.trans (Nat.testBit_lt_two_pow e))
  apply bound_of_line hx
  by_cases h31 : i < 31
  · exact h i h31
  have h799 : i = 799 := by
    by_contra ne
    have t : (2^31-1:ℕ) < 2^i := lt_of_lt_of_le (by decide : (2^31-1:ℕ)<2^31)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have m := Nat.testBit_mod_two_pow start 799 i
    rw [show start % 2^799 = 2^31-1 by decide,Nat.testBit_lt_two_pow t,hi,
      decide_eq_true (show i<799 by omega)] at m
    contradiction
  subst i
  have zero (j : ℕ) : col 799 j = 0 := by
    unfold col;split
    · simp [coef]
    simp
  simp [line,zero]

end ST.Kernel

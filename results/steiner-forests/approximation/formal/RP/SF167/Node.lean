import RP.SF167.High
namespace R67
open Finset
noncomputable section

def err : ℚ := ε
def compErr : ℚ := 1000000*ε

/-- The precise quantities compared at one node. Index by occurrence,
even when two purchases have identical physical support. -/
structure Outcomes (ι : Type) where
  mass : ι → ℚ
  buy : ι → ℚ
  rem : ι → ℚ
  nn : ∀ i, 0 ≤ mass i

namespace Outcomes
variable {ι : Type} [Fintype ι] (a : Outcomes ι)
def drift (T : ℚ) : ℚ := ∑ i, a.mass i * (a.buy i + r * a.rem i - r*T)
def total : ℚ := ∑ i, a.mass i
def weight : ℚ := 1 + p * a.total

theorem total_nn : 0 ≤ a.total := sum_nonneg fun i _ => a.nn i
theorem weight_ge : 1 ≤ a.weight := le_add_of_nonneg_right (mul_nonneg p_pos.le a.total_nn)
theorem weight_pos : 0 < a.weight := lt_of_lt_of_le zero_lt_one a.weight_ge

theorem step {T Z best ν : ℚ} (ht : 0 ≤ T) (hn : 0 ≤ ν)
    (hw : a.total ≤ B₀) (d : Z+p*a.drift T ≤ (r-δ)*T)
    (hm : ∀ i, a.rem i ≤ T)
    (hs : best ≤ Z) (hb : ∀ i, best ≤ a.buy i + (r+ν)*a.rem i) :
    best ≤ (r + max 0 (ν-debit))*T := by
  have hcomb : (best-r*T-ν*T) * a.total ≤ a.drift T := by
    unfold total drift
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (a.nn i)
    linarith only [hb i,mul_le_mul_of_nonneg_left (hm i) hn]
  let μ := max 0 (ν-debit)
  have hμ : 0 ≤ μ := le_max_left _ _
  have hdiff : ν-μ ≤ debit := by linarith only [show ν-debit ≤ μ from le_max_right _ _]
  have hd : p*a.total*(ν-μ) ≤ δ := by
    have ha : p*a.total ≤ 1 + p*B₀ := by linarith [mul_le_mul_of_nonneg_left hw p_pos.le]
    calc
      _ ≤ p*a.total*debit := mul_le_mul_of_nonneg_left hdiff (mul_nonneg p_pos.le a.total_nn)
      _ ≤ (1+p*B₀)*debit := mul_le_mul_of_nonneg_right ha debit_pos.le
      _ = δ := (mul_comm _ _).trans debit_mul
  change best ≤ (r+μ)*T
  apply le_of_mul_le_mul_left _ a.weight_pos
  unfold weight
  linarith only [mul_le_mul_of_nonneg_left hcomb p_pos.le,hs,d,
    mul_le_mul_of_nonneg_right hd ht,mul_nonneg hμ ht]

end Outcomes

def overhang (n : ℕ) : ℚ := max 0 (2-r-n*debit)
theorem overhang_nn (n : ℕ) : 0 ≤ overhang n := le_max_left _ _
theorem overhang_succ (n : ℕ) :
    overhang (n+1) = max 0 (overhang n-debit) := by
  unfold overhang
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub]
  rcases le_total 0 (2-r-↑n*debit) with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h,max_eq_left (by linarith [debit_pos] : 2-r-↑n*debit-debit ≤ 0),
      max_eq_left (by linarith [debit_pos] : (0:ℚ)-debit ≤ 0)]
theorem overhang_zero : r + overhang 0 = 2 := by norm_num [overhang,r]
theorem overhang_end : overhang depth = 0 := max_eq_left (sub_nonpos.mpr horizon)

end
end R67

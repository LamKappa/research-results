import RP.SF165.Ledger.Quantity
import RP.SF165.Ledger.Classes

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {n : ℕ}
open Supply.Grades

theorem rankLower (n u : ℕ) (h : 0 < u) : 10 ≤ 10^9*(n+1)*u*visits^3 := by
  unfold visits
  exact Quantity.magnitude (n:=n) h

theorem large (n : ℕ) : 10 ≤ horizonAt n := by
  unfold horizonAt
  exact rankLower n (arity n) (arity_pos n)

@[instance_reducible] def precision (n : ℕ) : Season.Precision := ⟨horizonAt n,large n⟩

variable [prec : Era.Season.Precision]
def Graded (n : ℕ) := Season.baseRank = horizonAt n

omit prec in
theorem certify (n m : ℕ) (hm : 10 ≤ m) (he : m = horizonAt n) :
    @Graded ⟨m,hm⟩ n := he

omit prec in
theorem precision_ok (n : ℕ) : @Graded (precision n) n :=
  certify n (horizonAt n) (large n) (Eq.refl (horizonAt n))

theorem three {n q : ℕ} (hq : 0 < q)
    (he : Season.baseRank = 10^9*(n+1)*q*visits^3) :
    Season.tiny ≤ 1/10^81 ∧ (n:ℚ)*Season.tiny ≤ 1/10^81 ∧
      (n:ℚ)*q*Season.tiny ≤ 1/10^81 ∧ Season.tiny*(((n:ℚ)+1)*q) = 1/10^81 := by
  unfold visits at he
  have hh := Quantity.scaled (n:=n) hq he
  have hs : (1:ℚ) ≤ q := Nat.one_le_cast.mpr hq
  have hn : 0 ≤ (n:ℚ) := Nat.cast_nonneg _
  have hz := Season.tiny_pos.le
  refine ⟨?_,?_,?_,hh⟩
  · rw [← hh]
    exact le_mul_of_one_le_right hz (one_le_mul_of_one_le_of_one_le (by linarith) hs)
  · have h₁ := le_mul_of_one_le_right (show 0 ≤ (n:ℚ)+1 by positivity) hs
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [h₁]) hz).trans_eq hh
  · rw [mul_comm _ Season.tiny]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg q)) hz).trans_eq hh

theorem all_estimates (he : Graded n) :
    Season.tiny ≤ 1/10^81 ∧ (n:ℚ)*Season.tiny ≤ 1/10^81 ∧
      (n:ℚ)*arity n*Season.tiny ≤ 1/10^81 ∧
        Season.tiny * (((n:ℚ)+1) * arity n) = 1/10^81 := by
  unfold Graded horizonAt at he
  exact three (n:=n) (q:=arity n) (arity_pos n) he

theorem grade_small (he : Graded n) : Season.tiny ≤ 1/10^81 := (all_estimates he).1
theorem grade_sub (he : Graded n) : Season.tiny ≤ Cfg.ε :=
  (grade_small he).trans (by norm_num [Cfg.ε])
theorem n_small (he : Graded n) : (n:ℚ) * Season.tiny ≤ 1/10^81 := (all_estimates he).2.1
theorem cost_small (he : Graded n) :
    (n:ℚ) * arity n * Season.tiny ≤ 1/10^81 := (all_estimates he).2.2.1
theorem graded (he : Graded n) :
    Season.tiny * (((n:ℚ)+1) * arity n) = 1/10^81 := (all_estimates he).2.2.2

end
end R65.Ledger

import RP.SF165.Ledger.Shared

namespace R65.Ledger.Quantity

open R67 R67.Era R67.Era.Season

theorem magnitude {n q : ℕ} (h : 0 < q) : 10 ≤ 10^9*(n+1)*q*(10^24)^3 := by
  have a : 10 ≤ 10^9*(n+1) := (show (10:ℕ) ≤ 10^9 by decide).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (a.trans (Nat.le_mul_of_pos_right _ h)).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem scaled {n q : ℕ} (h : 0 < q) [t : Precision]
    (he : Season.baseRank = 10^9*(n+1)*q*(10^24)^3) :
    Season.tiny*(((n:ℚ)+1)*q) = 1 / 10^81 := by
  have he' := congrArg (Nat.cast (R:=ℚ)) he
  push_cast at he'
  have he'' : (Season.baseRank:ℚ) = 10^81*(((n:ℚ)+1)*q) := by rw [he'];ring
  have hx : 0 < (q:ℚ) := Nat.cast_pos.mpr h
  have hs : 0 < ((n:ℚ)+1)*q := by positivity
  rw [Season.tiny,he'']
  have aux (z : ℚ) (h : 0 < z) : 1/(10^81*z)*z = (1:ℚ)/10^81 := by field_simp
  exact aux _ hs

end R65.Ledger.Quantity

import RealT4.Flip

namespace RealT4.Print
open RealT4.Schedule RealT4.Scale RealT4.Probability

theorem absorb_box {n w x y : ℕ} (h₁ : x ≤ wordCap n w) (h₂ : y ≤ 16*(n+1)) :
    x+y ≤ wordCap n (w+100) := by
  have hy : y ≤ wordCap n (8*12) := h₂.trans
    ((Nat.mul_le_mul_right _ (by decide : 16 ≤ 512)).trans (header_fit n))
  have hx := h₁.trans (cap_mono n (Nat.le_add_right w 96))
  have hz := hy.trans (cap_mono n (Nat.le_add_left _ w))
  apply le_trans (Nat.add_le_add hx hz)
  unfold wordCap
  rw [← Nat.mul_two]
  have ht : 2^((bits n+1)*(w+96))*2 = (2:ℕ)^((bits n+1)*(w+96)+1) :=
    (pow_succ _ _).symm
  rw [ht]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem two_le (n : ℕ) : 2 ≤ slack n := by
  have := root_pos n;have := root_lt_slack n;omega

theorem absorb_square {n L b t a : ℕ}
    (ht : t^2 ≤ L^2*(n+1)^3*slack n^b)
    (ha : a ≤ L*(16*(n+1))) :
    (t+a)^2 ≤ L^2*(n+1)^3*slack n^(b+10) := by
  have f₁ : 1024 ≤ slack n ^ 10 := Nat.pow_le_pow_left (two_le n) 10
  have f₂ : 1 ≤ slack n^b := Nat.pow_pos (slack_pos n)
  rw [pow_add,←mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ f₁)
  rcases le_total a t with h|h
  · apply le_trans (Nat.pow_le_pow_left (show t+a≤2*t by omega) 2)
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ ht).trans (by omega)
  · have he : t+a ≤ 2*(L*(16*(n+1))) := by omega
    apply le_trans (Nat.pow_le_pow_left he 2)
    calc
      _ = L^2*(n+1)^2*1024 := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
          (Nat.succ_pos n) (show 2≤3 by decide))) (Nat.le_mul_of_pos_right _ f₂)

theorem absorb_cube {n b t a : ℕ}
    (ht : t^3 ≤ (n+1)^5*slack n^b) (ha : a ≤ 16*(n+1)) :
    (t+a)^3 ≤ (n+1)^5*slack n^(b+15) := by
  have h₁ : 32768 ≤ slack n ^ 15 := Nat.pow_le_pow_left (two_le n) 15
  have h₂ : 1 ≤ slack n^b := Nat.pow_pos (slack_pos n)
  rw [pow_add,←mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ h₁)
  rcases le_total a t with h|h
  · apply le_trans (Nat.pow_le_pow_left (show t+a≤2*t by omega) 3)
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ ht).trans (by omega)
  · apply le_trans (Nat.pow_le_pow_left (show t+a≤2*(16*(n+1)) by omega) 3)
    calc
      _ = (n+1)^3*32768 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (Nat.succ_pos n)
          (show 3≤5 by decide)).trans (Nat.le_mul_of_pos_right _ h₂))

end RealT4.Print

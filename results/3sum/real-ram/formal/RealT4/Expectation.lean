import RealT4.BoundedRun

namespace RealT4.Schedule
open RealT4.Scale RealT4.Circuit RealT4.Machine RealT4.Probability

theorem cap_mono {a b : ℕ} (n : ℕ) (h : a ≤ b) : wordCap n a ≤ wordCap n b :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem widen_heap {h k : ℕ} {J : Heap} (hh : Sound h J) (e : h ≤ k) : Sound k J := by
  intro p hp
  have hm := hh _ hp
  cases he : J.mem p <;> rw [he] at hm <;> simp only [Cell.legal] at hm ⊢ <;>
    first | assumption | exact le_trans hm e

theorem slow_one (h k : ℕ) : 1 ≤ slow h k := by have := slow_lt h k;omega
theorem slow_three (h : ℕ) : 5 ≤ slow h 3 := by
  exact le_trans (by decide : 5 ≤ (2:ℕ)^3)
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem average {A : Type} (l : List A) (f v : A → ℕ) (h k e a : ℕ)
    (ha : 1 ≤ a) (h₁ : ∀ x ∈ l, f x ≤ bill h (v x) k)
    (h₂ : total l v ≤ l.length * (2*(a+1)*slow h e)) :
    total l f ≤ l.length * (a * slow h (e+3+k)) := by
  have he := slow_one h e
  have hg : total l v + l.length ≤ l.length * (a*slow h (e+3)) := by
    have hs : 2*(a+1)*slow h e + 1 ≤ a * slow h (e+3) := by
      rw [slow_add]
      have hm := Nat.mul_le_mul_left (a * slow h e) (slow_three h)
      nlinarith [Nat.mul_le_mul_right (slow h e) ha]
    apply le_trans _ (Nat.mul_le_mul_left l.length hs)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hb := total_le (xs:=l) (f:=f) (g:=fun x => (v x+1)*slow h k) h₁
  rw [total_right, total_sum, total_const, Nat.mul_one] at hb
  apply hb.trans
  rw [slow_add _ (e+3) k,← mul_assoc a,← mul_assoc l.length]
  exact Nat.mul_le_mul_right _ hg

theorem slack_64 (n : ℕ) : 64 ≤ slack n ^ 6 := by
  have h : 2 ≤ slack n := by
    have := root_lt_slack n
    have := root_pos n
    omega
  exact Nat.pow_le_pow_left h 6

theorem average_square {n T L b : ℕ}
    (h : T ≤ L * (rateR (Scale.scale n) * slow (H n) b)) :
    T^2 ≤ L^2 * (n+1)^3 * slack n ^ (18+10*b) := by
  apply le_trans (Nat.pow_le_pow_left h 2)
  rw [mul_pow,mul_pow,r_power]
  have ha := (size_le n).trans (Nat.mul_le_mul_right _ (slack_64 n))
  have hb := slow_bound n b
  apply le_trans (Nat.mul_le_mul_left (L^2)
    (Nat.mul_le_mul (Nat.pow_le_pow_left ha 3) (Nat.pow_le_pow_left hb 2)))
  exact le_of_eq (by rw [pow_add,pow_mul (slack n) 10,mul_pow,←pow_mul,←pow_mul]; ring)

theorem worst_cube {n T b : ℕ}
    (h : T ≤ rateD (Scale.scale n) * slow (H n) b) :
    T^3 ≤ (n+1)^5 * slack n ^ (30+15*b) := by
  apply le_trans (Nat.pow_le_pow_left h 3)
  rw [mul_pow,d_power]
  have ha := (size_le n).trans (Nat.mul_le_mul_right _ (slack_64 n))
  have hb := slow_bound n b
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left ha 5) (Nat.pow_le_pow_left hb 3))
  exact le_of_eq (by rw [pow_add,pow_mul (slack n) 15,mul_pow,←pow_mul,←pow_mul]; ring)

end RealT4.Schedule

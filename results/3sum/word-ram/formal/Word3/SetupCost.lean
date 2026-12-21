import Word3.RoundRun

/-! Upper bounds on the actual static preparation program. Its workspace
grows as n times a fixed polynomial in the bit width. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Setup
open Ram Source Trie Probe.Axes Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

variable (T : Routes.Kit κ p m k) (w : ℕ) (u : Prepare.Data T w)
theorem tick_bound : ticks u ≤ 12*u.n := by
  have h := u.amount.trans (u.small_power (by decide : 2763205 ≤ Scale.reserve-1))
  unfold ticks;omega

theorem end_bound : tail u ≤ (u.n+1)*(256+rankOrder + 21*digits u) := by
  have h₁ := u.ok.lengthA
  have h₂ := u.ok.lengthB
  have h₃ := u.ok.lengthC
  have h₄ := u.matrix_linear
  have h₅ := u.small
  unfold tail coeff ranks bank pitch front matrix output reps Rank.Raw.total
  rw [Nat.succ_mul u.n,Nat.mul_add u.n (256+rankOrder),Nat.mul_add u.n 256,
    Nat.mul_left_comm u.n 21,Nat.mul_add 3 2,Nat.mul_add 7]
  omega

theorem end_price : ∃ k, ∀ x : Prepare.Data T w, tail x ≤ charge x.n x.n k := by
  have td : Tiny (Prepare.Data.n (T:=T) (w:=w)) digits :=
    ((depth_read κ (raw T w).size).short.tiny)
  obtain ⟨q,h⟩ := (Tiny.const _ (256+rankOrder)).add ((Tiny.const _ 21).mul td)
  exact ⟨q,fun u => (end_bound _ _ u).trans (Nat.mul_le_mul_left _ (h u))⟩

theorem combined (n t k : ℕ) (h : t ≤ 12*n) :
    16+charge n t k+1 ≤ charge n n (12+k+17+1) := by
  have r : t+1 ≤ (n+1)*bits n^12 :=
    (by omega : t+1 ≤ (n+1)*12).trans (Nat.mul_le_mul_left _ (fixed (bits_two _) 12))
  have p : charge n t k ≤ charge n n (12+k) := by
    rw [charge,charge,pow_add,←mul_assoc]
    exact Nat.mul_le_mul_right _ r
  exact (by omega : 16+charge n t k+1 ≤ charge n t k+17).trans (charge.extra p 17)

theorem charge_word (n k : ℕ) : charge n n k ≤ limit n (1+2*k) := by
  have r : n+1 ≤ (n+2)^1 := by rw [pow_one];omega
  exact times_bound r ((Nat.pow_le_pow_left bits_le _).trans_eq (pow_mul _ _ _).symm)

end Word3.Setup

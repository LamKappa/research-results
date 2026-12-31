import RP.SF165.Stop.Flow

/-! Second-place recurrence, including the exact weight of the prefix.
No expression unfolds the fixed long clock numerals. -/

namespace R65.Stop
noncomputable section
open Finset Clock
open scoped Classical

def qz (n : ℕ) := 1 - z n

theorem qz_nn (n : ℕ) : 0 ≤ qz n := sub_nonneg.mpr (z_le n)

theorem qz_step (n : ℕ) : qz (n+1) = qz n + z n * Cfg.h := by
  rw [qz,qz,z_succ]
  ring

theorem qz_pos (n : ℕ) : 0 < qz (n+1) := by
  rw [qz_step]
  exact add_pos_of_nonneg_of_pos (qz_nn _) (mul_pos (z_pos _) Cfg.h_pos)

theorem U_exact (n : ℕ) : qz (n+1) * U n = qz n - n*Cfg.h*z n := by
  have he : 1-(1-Cfg.h)*z n = qz (n+1) := by rw [qz,z_succ,mul_comm]
  rw [U,he,mul_div_cancel₀ _ (qz_pos _).ne',qz]
  ring

theorem U_zero : U 0 = 0 := by
  have h := U_exact 0
  rw [show qz 0=0 by rw [qz,z_start,sub_self],Nat.cast_zero,zero_mul,zero_mul,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (qz_pos _).ne'

theorem U_step (n : ℕ) :
    qz (n+2)*U (n+1) = qz (n+1)*(Cfg.h+(1-Cfg.h)*U n) := by
  rw [U_exact, mul_add,← mul_assoc (qz (n+1)) (1-Cfg.h),mul_comm (qz (n+1)) (1-Cfg.h),
    mul_assoc (1-Cfg.h),U_exact,qz_step,z_succ,Nat.cast_add,Nat.cast_one,qz]
  ring

theorem U_nn (n : ℕ) : 0 ≤ U n := by
  induction n with
  | zero => exact U_zero.ge
  | succ n ih =>
    have h := mul_nonneg (qz_nn (n+1)) (add_nonneg Cfg.h_pos.le
      (mul_nonneg (sub_pos.mpr Cfg.h_small).le ih))
    rw [← U_step] at h
    exact nonneg_of_mul_nonneg_right h (qz_pos _)

theorem U_le (n : ℕ) : U n ≤ 1 := by
  apply (mul_le_mul_iff_right₀ (qz_pos n)).mp
  rw [U_exact,mul_one,qz_step]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) Cfg.h_pos.le)
    (z_pos _).le)).trans (le_add_of_nonneg_right (mul_pos (z_pos _) Cfg.h_pos).le)

theorem blend {C D H W : ℚ} {n : ℕ}
    (h₁ : z (n+1)*C - qz (n+1)*D ≤ W)
    (h₂ : z (n+1)*(C - Cfg.h*(H-D) - (1-Cfg.h)*U n*H) ≤ W) :
    z (n+1)*(C - U (n+1)*H) ≤ W := by
  apply (mul_le_mul_iff_right₀ (qz_pos (n+1))).mp
  calc
    _ = z (n+1)* (qz (n+2)*C - (qz (n+2)*U (n+1))*H) := by ring
    _ = z (n+1)*Cfg.h*(z (n+1)*C - qz (n+1)*D) + qz (n+1)*
        (z (n+1)*(C - Cfg.h*(H-D) - (1-Cfg.h)*U n*H)) := by
      rw [U_step, qz_step (n+1)]
      ring
    _ ≤ z (n+1)*Cfg.h*W + qz (n+1)*W :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_pos (z_pos _) Cfg.h_pos).le)
        (mul_le_mul_of_nonneg_left h₂ (qz_nn _))
    _ = _ := by rw [qz_step (n+1)]; ring

end
end R65.Stop

import RP.SF165.Core.Schedule
import Mathlib.Algebra.BigOperators.Intervals

namespace R65.Clock
open Finset Cfg
set_option maxHeartbeats 1000000

theorem time_steps : 0 < n ∧ n < m ∧ m < N ∧ i ≤ n ∧ (N:ℚ)*h < 1 := by decide +kernel

theorem linearSum (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ico a b, h*z j) = z a - z b := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab,ih,z_succ]
    ring

theorem squareSum (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ico a b, h*(z j)^2) = ((z a)^2 - (z b)^2) / (2-h) := by
  have hp : 0 < 2-h := by linarith [h_small]
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab,ih,z_succ]
    field_simp
    ring

theorem back {j : ℕ} (hj : j < N) : z (N-j-1)*z j = z N / (1-h) := by
  rw [eq_div_iff (sub_pos.mpr h_small).ne',← z_add,← z_succ]
  congr 1
  omega

variable (P T : ℚ) (x : Exposure) (L D₁ D₂ Δ : ℚ)

theorem start :
    (∑ j ∈ Ico 0 n, h * quote P T x L D₁ D₂ Δ j) =
      (1-z n)*(T+x.G) + e₀*(D₁+L) := by
  calc
    _ = ∑ j ∈ Ico 0 n, (h*z j*(T+x.G-D₁-L) + h*(D₁+L)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [quote, ite_eq_left (mem_Ico.mp hj).2]
      ring
    _ = _ := by
      rw [sum_add_distrib,← sum_mul, linearSum _ _ n.zero_le,z_start,sum_const,
        nsmul_eq_mul,Nat.card_Ico,Nat.sub_zero]
      unfold e₀
      ring

theorem middle :
    (∑ j ∈ Ico n m, h * quote P T x L D₁ D₂ Δ j) =
      (z n-z m)*(T+x.S1-L)+ (F₀+U i*S/z i)*x.H P-F₀*(D₂-Δ) := by
  calc
    _ = ∑ j ∈ Ico n m, (h*z j*(T+x.S1-L+x.H P-(D₂-Δ)) +
          h*(z j)^2 * (((U i-1)*x.H P+(D₂-Δ))/z i)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [quote,ite_eq_right (not_lt_of_ge (mem_Ico.mp hj).1),ite_eq_left (mem_Ico.mp hj).2]
      ring
    _ = _ := by
      have nm := time_steps.2.1.le
      rw [sum_add_distrib,← sum_mul,← sum_mul,linearSum _ _ nm,squareSum _ _ nm]
      unfold F₀ S
      ring

theorem last :
    (∑ j ∈ Ico m N, h * quote P T x L D₁ D₂ Δ j) =
      (z m-z N)*(T+x.S1) + (z m-z N-R₁)*(x.H P-D₂)
      - ((N-m:ℕ)*h*z N/(1-h))*x.X - (z N*(z m-z N)/(1-h))*x.H2 := by
  calc
    _ = ∑ j ∈ Ico m N, (h*z j*(T+x.S1+x.H P-D₂-z N/(1-h)*x.H2)
        - h*(z j)^2*(x.H P-D₂) - h*(z N/(1-h))*x.X) := by
      refine sum_congr rfl fun j hj => ?_
      have h1 := (mem_Ico.mp hj).1
      rw [quote,ite_eq_right (not_lt_of_ge (time_steps.2.1.le.trans h1)),ite_eq_right (not_lt_of_ge h1)]
      rw [← back (mem_Ico.mp hj).2]
      ring
    _ = _ := by
      have mn := time_steps.2.2.1.le
      rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,linearSum _ _ mn,
        squareSum _ _ mn,sum_const,nsmul_eq_mul,Nat.card_Ico]
      unfold R₁
      ring

theorem sum :
    (∑ j ∈ range N, h * quote P T x L D₁ D₂ Δ j) =
     k'*(T+x.G) + ran*x.D + eta*x.H P + e₀*D₁-ev*D₂+F₀*Δ +
     (e₀-z n+z m)*L - ((N-m:ℕ)*h*z N/(1-h))*x.X - (z N*(z m-z N)/(1-h))*x.H2 := by
  rw [← Nat.Ico_zero_eq_range,← sum_Ico_consecutive _ m.zero_le time_steps.2.2.1.le,
    ← sum_Ico_consecutive _ n.zero_le time_steps.2.1.le,start,middle,last]
  unfold eta ev F₀ ran k' Exposure.S1
  ring

theorem stopping {P T Z : ℚ} {x : Exposure} (cert : Numeric) (he : Evidence P T Z x) :
    Z ≤ aggregate P T x := by
  obtain ⟨l,d₁,d₂,delta,hl,hd,hδ,hu,hz⟩ := he
  apply hz.trans
  rw [sum]
  have ea := mul_le_mul_of_nonneg_left hu cert.sign
  have eb := mul_le_mul_of_nonneg_right cert.mid hd
  have ec := mul_le_mul_of_nonneg_right cert.lo hδ
  have ed := mul_le_mul_of_nonneg_right cert.hi hl
  unfold aggregate bx ba b₂ b₃ bp err Exposure.H Exposure.S1 Exposure.D
  linarith only [ea,eb,ec,ed]
end R65.Clock

import RP.SF165.Stop.Units

/-! Work in integral counts of the common price step. Each key earns
at most one step at a failed call, and is debited exactly one on success.
The sum of successful incidences of any key is bounded by the number of
failures. This permits a fixed step independent of the number of keys. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

def quote (p : V → ℚ) (d : V → ℕ) (v : V) :=
  p v - Cfg.h*(d v:ℚ)*p v

def reserve (p : V → ℚ) (s : Finset V) (d : V → ℕ) :=
  ∑ v ∈ s, Cfg.h/2 * (d v:ℚ)^2 * p v

def spend (d : V → ℕ) (b : Finset V) (v : V) := d v + if v ∈ b then 1 else 0

def earn (d : V → ℕ) (v : V) := d v - 1

omit [DecidableEq V] in
theorem price_cap (hp : 0 ≤ p v) (d : V → ℕ) : quote p d v ≤ p v :=
  sub_le_self _ (mul_nonneg (mul_nonneg Cfg.h_pos.le (Nat.cast_nonneg _)) hp)

omit [DecidableEq V] in
theorem enough (hp : 0 < p v) (h : Cfg.h*p v ≤ quote p d v) : d v < D := by
  by_contra! hn
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show (D:ℚ) ≤ d v by exact_mod_cast hn) Cfg.h_pos.le) hp.le
  rw [step,one_mul] at hl
  exact (mul_pos Cfg.h_pos hp).not_ge (h.trans (sub_nonpos.mpr hl))

omit [DecidableEq V] in
theorem safe (hp : ∀ v ∈ s, 0 ≤ p v) (d : V → ℕ) : 0 ≤ reserve p s d :=
  sum_nonneg fun _ hv => mul_nonneg (mul_nonneg (by exact div_nonneg Cfg.h_pos.le (by norm_num))
    (sq_nonneg _)) (hp _ hv)

omit [DecidableEq V] in
theorem initial (p : V → ℚ) (s : Finset V) :
    reserve p s (fun _ => D) = Cfg.h/2*copies*mass p s := by
  rw [mass,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [copies,Nat.cast_pow]

theorem success (hs : b ⊆ s) (h : c ≤ mass (quote p d) b) :
    reserve p s (spend d b) ≤ reserve p s d +
      (mass p b-c) + Cfg.h/2*mass p b := by
  have he : reserve p s (spend d b) - reserve p s d =
      mass p b - mass (quote p d) b + Cfg.h/2*mass p b := by
    unfold reserve mass
    rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    have hh :
        (∑ v ∈ b, (p v - quote p d v + Cfg.h/2*p v)) =
        ∑ v ∈ s, if v ∈ b then (p v - quote p d v + Cfg.h/2*p v) else 0 := by
      rw [sum_ite_mem,inter_eq_right.mpr hs]
    rw [hh]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ b
    · simp only [spend,hv,ite_true,Nat.cast_add,Nat.cast_one,quote]; ring
    simp [spend,hv]
  linarith only [he,h]

omit [DecidableEq V] in
theorem failed_one (hp : 0 ≤ p v) (d : V → ℕ) :
    Cfg.h/2 * (earn d v:ℚ)^2*p v ≤
      Cfg.h/2 * (d v:ℚ)^2*p v + (quote p d v - p v) + Cfg.h/2*p v := by
  unfold earn quote
  cases he : d v with
  | zero =>
    simp only [Nat.zero_sub,Nat.cast_zero]
    linarith only [mul_nonneg Cfg.h_pos.le hp]
  | succ n =>
    rw [Nat.succ_sub_one,Nat.cast_succ]
    exact le_of_eq (by ring)

omit [DecidableEq V] in
theorem failure (hp : ∀ v ∈ s, 0 ≤ p v) (h : mass (quote p d) s ≤ c + 5*Cfg.h*mass p s) :
    reserve p s (earn d) ≤ reserve p s d + (c+(11*Cfg.h/2-1)*mass p s) := by
  have hl := sum_le_sum (s:=s) fun _ hv => failed_one (hp _ hv) d
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum] at hl
  unfold reserve mass
  unfold mass at h
  linarith only [hl,h]


end
end R65.Stop.Units

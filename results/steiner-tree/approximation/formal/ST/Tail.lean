import ST.Window
import KSum.Witness

/-! Exact algebraic evaluation of the negative tail. No finite cutoff
is used to infer an inequality about an infinite family. -/
namespace ST.Local
open KSum

def paid : ℕ → ℚ
  | 0 => 0
  | n+1 => paid n + (1/2:ℚ)^(n-1)*rebate (n+1)

def rest (j : ℕ) : ℚ :=
  (1/2:ℚ)^(j+10) * ((beta 12:ℚ) / endpoint - ((j:ℚ)+2)/156)

def limit : ℚ := 408312323 / 312000000000

theorem rest_nonpos (j : ℕ) : rest j ≤ 0 := by
  unfold rest
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  norm_num [beta,endpoint]
  linarith [Nat.cast_nonneg (α:=ℚ) j]

theorem exact_tail (j : ℕ) : paid (12+j) + rest j = limit := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [← ih,Nat.add_succ,paid,rest,rest,rebate,min_eq_right (by omega : 12 ≤ 12+j+1),
      show 12+j+1-12=j+1 by omega,show 12+j-1=j+10+1 by omega,show j+1+10=j+10+1 by omega,
      pow_succ,Nat.cast_succ]
    ring

theorem small_paid (i : ℕ) (h : i < 10) : limit ≤ paid (i+2) := by
  have z : (List.range 10).all (fun n => decide (limit ≤ paid (n+2))) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp z i (List.mem_range.mpr h))

theorem paid_lower {n : ℕ} (h : 2≤n) : limit ≤ paid n := by
  by_cases u : n<12
  · simpa [Nat.sub_add_cancel h] using small_paid (n-2) (by omega)
  have a := exact_tail (n-12)
  rw [show 12+(n-12)=n by omega] at a
  linarith [rest_nonpos (n-12)]

noncomputable def earned (n : ℕ) : ℝ := paid n

theorem earned_step (n : ℕ) : earned (n+1) = earned n +
    (1/2:ℝ)^(n-1) * (rebate (n+1) : ℝ) := by
  simp only [earned,paid,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
    Rat.cast_one,Rat.cast_ofNat]

theorem earned_sum (n : ℕ) : earned n = ∑ i ∈ Finset.range n,
    (1/2:ℝ)^(i-1)*(rebate (i+1) : ℝ) := by
  induction n with
  | zero => simp [earned,paid]
  | succ n ih => rw [earned_step,Finset.sum_range_succ,ih]

theorem at_depth (h : ℕ) : KSum.Anchor.bound h - earned (h-3) ≤
    Real.log 4 - 1306/1000000 := by
  by_cases hh : h<5
  · have t := geometric_harmonic_bound (h+1)
    rw [Finset.sum_range_succ] at t
    change KSum.Anchor.bound h + _ ≤ _ at t
    have z : (1306/1000000:ℝ) ≤ earned (h-3) + (1/2:ℝ)^h/↑(h+1:ℕ) := by
      rcases (show h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        norm_num [earned,paid,rebate,beta,endpoint]
    linarith
  have y : (1306/1000000:ℝ) ≤ earned (h-3) := by
    have t : (1306/1000000:ℚ) ≤ paid (h-3) :=
      le_trans (by decide +kernel : (1306/1000000:ℚ) ≤ limit) (paid_lower (by omega))
    unfold earned
    have v : ((1306/1000000:ℚ) : ℝ) ≤ (paid (h-3) : ℝ) := by exact_mod_cast t
    push_cast at v
    exact v
  exact sub_le_sub (KSum.Anchor.bound_le_log h) y

end ST.Local

import Word3.OrbitBatch

/-!
Combined finite and asymptotic interface for (19), (20) and the selection
of shifts in (27). This does not assert any complexity bound for decoding,
enumerating the table, or operating a Word RAM.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Orbit
open Filter
open scoped BigOperators Classical
open Shifts

variable {p k : ℕ} [Fact p.Prime]

theorem selected_rates {ε : ℝ} (b : Fixed p k) (hr : Rates ε b)
    (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ)
    {S : Finset (Binary n)} (hs : 0 ∉ S) :
    let R := Shifts.chosen b.design I n
    charge b.design R (1/2) S ≤ 2 * ((3/2:ℝ)^n *
      (2:ℝ)^(((ε - 26545/100000) * M k) * Fintype.card I)) ∧
    charge b.design R 2 S ≤ 2 * ((3:ℝ)^n *
      (2:ℝ)^(((ε + (331/1000)*(120395/100000)) * M k) * Fintype.card I)) := by
  intro R
  obtain ⟨hl,hh⟩ := subset_bounds b.design R (chosen_bound b.design I n) hs
  constructor
  · rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact hl.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (moment_nonneg (by norm_num) b.design) hr.inverse _) (by positivity)) (by positivity))
  · rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (moment_nonneg (by norm_num) b.design) hr.forward _) (by positivity)) (by positivity))

/-- For a fixed p, sufficiently large k permits one finite table to be used
at every subsequent direct length and number of blocks. -/
theorem uniform_table {ε : ℝ} (he : 0 < ε) (hp : 4 < p) :
    ∀ᶠ k : ℕ in atTop, ∃ b : Fixed p k, Certified p b ∧ Rates ε b ∧
      ∀ I : Type, ∀ [Fintype I] [DecidableEq I], ∀ n : ℕ,
        Simultaneous b.design (chosen b.design I n) := by
  filter_upwards [eventual_rates he hp] with k hk
  obtain ⟨b,hb,hr⟩ := hk
  exact ⟨b,hb,hr,fun I _ _ n => chosen_bound _ _ _⟩

end Word3.Orbit

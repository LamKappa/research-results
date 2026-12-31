import RP.SF165.Rate.Rows

/-! Dot-product forms used by the physical four-column accounting and
the late-track restrictions on unspent funds. -/
namespace R65.Rate.Span

theorem G_eq (y : Span) (s f : ℚ) :
    y.gainG s f = max 0 (min ((s-f)*y.total-y.single) (2*(y.via+y.other))) := by
  unfold gainG
  congr 2 <;> simp [dot,earlyG,total] <;> ring

theorem A_eq (y : Span) (f : ℚ) :
    y.gainA f = max 0 (y.via+y.other-y.single-f*y.total) := by
  unfold gainA
  congr 1
  simp only [dot,earlyA,total]
  ring

theorem U_eq (y : Span) (f : ℚ) :
    y.gainU f = max 0 (2*y.via-(1+f)*y.total) := by
  unfold gainU
  congr 1
  simp only [dot,earlyU,total]
  ring

theorem G_bound (y : Span) (s f : ℚ) :
    0 ≤ y.gainG s f ∧ y.gainG s f ≤ 2*(y.via+y.other) := by
  rw [G_eq]
  exact ⟨le_max_left _ _,
    max_le (by linarith only [y.nonneg]) (min_le_right _ _)⟩

theorem A_bound (y : Span) {f : ℚ} (hf : 0 ≤ f) :
    0 ≤ y.gainA f ∧ y.gainA f ≤ y.via+y.other := by
  rw [A_eq]
  exact ⟨le_max_left _ _,max_le (by linarith only [y.nonneg])
    (by linarith only [y.nonneg,mul_nonneg hf y.total_nonneg])⟩

theorem U_bound (y : Span) {f : ℚ} (hf : 0 ≤ f) :
    0 ≤ y.gainU f ∧ y.gainU f ≤ y.via := by
  rw [U_eq]
  have he : y.via ≤ y.total := by unfold total; linarith only [y.nonneg]
  exact ⟨le_max_left _ _,max_le y.nonneg.2.1
    (by linarith only [he,mul_nonneg hf y.total_nonneg])⟩

theorem standard_cap (y : Span) {s : ℚ} (hs : 0 ≤ s) :
    y.standard s ≤ min s 2 * y.total := by
  have h : min s 1 ≤ min s 2 := min_le_min le_rfl (by norm_num)
  have h' := mul_le_mul_of_nonneg_right h (add_nonneg y.nonneg.1 y.nonneg.2.2.1)
  have h'' := mul_nonneg (le_min hs (show (0:ℚ) ≤ 2 by norm_num)) y.nonneg.2.2.2
  unfold standard total at *
  linarith only [h',h'']

theorem flexible_cap (y : Span) {s f : ℚ} (hs : 0 ≤ s) (hf : 0 ≤ f) :
    y.bothWays s f ≤ s*y.total := by
  have h : max 0 (s-Cfg.R*f) ≤ s :=
    max_le hs (sub_le_self _ (mul_nonneg (show 0 ≤ Cfg.R by decide +kernel) hf))
  exact max_le (min_le_left _ _)
    ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right h y.total_nonneg))

end R65.Rate.Span

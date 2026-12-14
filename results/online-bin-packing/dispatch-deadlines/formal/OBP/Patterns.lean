import OBP.Phase

/-! # Stock and potential changes

In each outcome of `phase`, `k` old tiny items exactly fill the space
left by the first items. The new stock consists of the reused tiny items
`u` and the reused medium items `v`. The bounds are uniform over all
choices of the opening time in the tiny prefix.
-/

namespace OBP

theorem patterns (S : List ℝ → Multiset ℝ → Multiset ℝ → Prop)
    (start : S [] 0 0) (step : ExtendsPhase S)
    (N : ℕ) (q : ℝ) (hq : 0 < q) (hu : q ≤ 1/39) (hn : 1/3 = (N : ℝ)*q) :
    ∃ (L : List ℝ) (e u v : Multiset ℝ) (k : ℕ),
      S L e (u + v) ∧ e.sum + (k : ℝ)*q = 1 ∧
      (∀ x ∈ u, x = q) ∧ (∀ x ∈ v, x = 1/3 ∨ x = 1/3 + 6*q) ∧
      let f := u.sum - (k : ℝ)*q
      let j := f - (v.card : ℝ)/6
      let p := (e.card : ℝ) - (16/7 - 12*q) - 9/7*(f + v.sum)
      (-1 : ℝ) ≤ j ∧ 3*q/7 ≤ p ∧ 0 ≤ p + 3/7*j := by
  have hN : 5 ≤ N := by
    by_contra! h
    have h' : (N : ℝ) < 5 := by exact_mod_cast h
    linarith [mul_lt_mul_of_pos_right h' hq]
  let n := 2*N + 3
  have hn' : ((n : ℝ) + 1)*q = 2/3 + 4*q := by
    dsimp [n]
    push_cast
    linarith
  have tiny (m : ℕ) : ∀ x ∈ Multiset.replicate m q, x = q :=
    fun _ hx => Multiset.eq_of_mem_replicate hx
  obtain ⟨L, h | h | h | h⟩ := phase S start step q n hq hu hn'
  · -- E
    obtain ⟨m, hm, hs⟩ := h
    have h2 : 2 ≤ 3*N := by omega
    have hm' : (m : ℝ) < n := by exact_mod_cast hm
    have upper := mul_lt_mul_of_pos_right hm' hq
    have lower : 0 ≤ (m : ℝ)*q := by positivity
    refine ⟨L, q ::ₘ q ::ₘ 0, Multiset.replicate m q, 0, 3*N - 2,
      by simpa using hs, ?_, tiny m, by simp, ?_⟩
    · norm_num [Nat.cast_sub h2]
      linarith
    · norm_num [Nat.cast_sub h2, Multiset.sum_replicate, nsmul_eq_mul]
      exact ⟨by linarith, by linarith, by linarith⟩
  · -- Y
    refine ⟨L, (1/3 + 6*q) ::ₘ (1/3 - 2*q) ::ₘ q ::ₘ 0,
      Multiset.replicate n q, 0, N - 5, by simpa using h, ?_, tiny n, by simp, ?_⟩
    · norm_num [Nat.cast_sub hN]
      linarith
    · norm_num [Nat.cast_sub hN, Multiset.sum_replicate, nsmul_eq_mul]
      exact ⟨by linarith, by linarith, by linarith⟩
  · -- Z
    refine ⟨L, (1/3) ::ₘ (1/3 - 2*q) ::ₘ (1/3 - 2*q) ::ₘ q ::ₘ 0,
      Multiset.replicate n q, (1/3 + 6*q) ::ₘ 0, 3,
      by simpa only [Multiset.add_cons, add_zero] using h, ?_, tiny n, by simp, ?_⟩
    · norm_num
      linarith
    · norm_num [Multiset.sum_replicate, nsmul_eq_mul]
      exact ⟨by linarith, by linarith, by linarith⟩
  · -- C
    refine ⟨L, (1/3 + 3*q) ::ₘ (1/3 - 2*q) ::ₘ (1/3 - 2*q) ::ₘ q ::ₘ 0,
      Multiset.replicate n q, (1/3) ::ₘ (1/3 + 6*q) ::ₘ 0, 0,
      by simpa only [Multiset.add_cons, add_zero] using h, ?_, tiny n, by simp, ?_⟩
    · norm_num
      linarith
    · norm_num [Multiset.sum_replicate, nsmul_eq_mul]
      exact ⟨by linarith, by linarith, by linarith⟩

end OBP

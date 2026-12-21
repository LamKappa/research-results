import Word3.OriginalRows
import Word3.RateReading

/-! Consequences on the very same store, not on a fresh run.
Counts and signed sums use a set of original index pairs. -/
set_option autoImplicit false
namespace Word3

set_option exponentiation.threshold 20000 in
theorem Solves.readJoint {code : Ram.Code} {κ h d C : ℕ} (ok : Solves code κ h d C) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ n (x : Instance), Admissible x n κ h →
      ∃ out s t, Completion code n d x out s t ∧ x.Rows out ∧
        limit n d ≤ 2^(((n+2).log2+1)*d) ∧
        (0 < n → (total n s t : ℝ) ≤ A * (n:ℝ)^((18357:ℝ)/10000) ∧
                  (s:ℝ) ≤ B * (n:ℝ)^((1663:ℝ)/1000)) := by
  refine ⟨factor C 18357 10000,factor C 1663 1000,factor_pos ..,factor_pos ..,?_⟩
  intro n x hx
  obtain ⟨out,s,t,r,ht,hs⟩ := ok n x hx
  refine ⟨out,s,t,r,r.correct.rows,word_width _ _,?_⟩
  intro hn
  have time := power_read ht (by decide) hn
  have space := power_read hs (by decide) hn
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at time space
  exact ⟨time,space⟩

end Word3

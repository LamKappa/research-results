import Word3.AllTargets
import Word3.ReadJoint

/-! Deterministic all-target integer 3SUM on a short-word Word RAM.
The input size, entries, signs, multiplicities and target order are
unrestricted within the stated polynomial bounds. -/
set_option autoImplicit false
namespace Word3

/-- One program per input class. All outputs, including exact signed
products summed over position pairs, concern the run that pays both
bounds. Correctness and the finite machine contract also cover n = 0. -/
theorem word_ram_theorem (κ h : ℕ) (hκ : 0 < κ) :
    ∃ (code : Ram.Code) (d : ℕ) (A B : ℝ), 0 < d ∧ 0 < A ∧ 0 < B ∧
    ∀ n (x : Instance), Admissible x n κ h →
      ∃ out s t, Completion code n d x out s t ∧ x.Rows out ∧
        limit n d ≤ 2^(((n+2).log2+1)*d) ∧
        (0 < n → (total n s t : ℝ) ≤ A * (n:ℝ)^((18357:ℝ)/10000) ∧
                  (s:ℝ) ≤ B * (n:ℝ)^((1663:ℝ)/1000)) := by
  obtain ⟨code,d,C,hd,_,ok⟩ := all_targets_word_ram κ h hκ
  obtain ⟨A,B,hA,hB,both⟩ := ok.readJoint
  exact ⟨code,d,A,B,hd,hA,hB,both⟩

end Word3

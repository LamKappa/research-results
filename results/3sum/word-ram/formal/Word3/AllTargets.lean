import Word3.MainLarge
import Word3.PlacementTheorem

/-! Uniform short-word all-target 3SUM. The rational constant tables,
cutoffs, tree, word coefficient and joint resource constant are chosen
before n and the lists. The computed output occupies the first four
words per target in the same final store. -/
set_option autoImplicit false
namespace Word3

/-- The unconditional deterministic Word RAM theorem. -/
theorem all_targets_word_ram : AllTargetsWordRAM := by
  intro κ h hκ
  obtain ⟨p,hp,m,k,⟨T⟩⟩ := Routes.prepare hκ (prices ℚ)
  exact Main.solve T h

set_option exponentiation.threshold 20000 in
/-- Expose the joint quantifiers of the public theorem. Completion
contains the actual zero-start instruction trace and all answer fields. -/
theorem all_targets_joint (κ h : ℕ) (hκ : 0 < κ) :
    ∃ (code : Ram.Code) (d C : ℕ), 0 < d ∧ 0 < C ∧
      ∀ n (x : Instance), Admissible x n κ h →
      ∃ out s t, Completion code n d x out s t ∧
        total n s t ^ 10000 ≤ C * (n+2)^18357 ∧ s^1000 ≤ C * (n+2)^1663 := by
  obtain ⟨code,d,C,hd,hC,ok⟩ := all_targets_word_ram κ h hκ
  refine ⟨code,d,C,hd,hC,?_⟩
  intro n x hx
  obtain ⟨out,s,t,run,time,space⟩ := ok n x hx
  exact ⟨out,s,t,run,time,space⟩

end Word3

import OBP.Phase

namespace OBP

/-- Feed the seed phase exactly `k` tiny items. Its first and reused items
partition the entire input, regardless of the opening decisions. -/
theorem phaseSeed (S : List ℝ → Multiset ℝ → Multiset ℝ → Prop)
    (start : S [] 0 0) (step : ExtendsPhase S)
    (q : ℝ) (k : ℕ) (hq : 0 < q) (hu : q ≤ 1) :
    ∃ (L : List ℝ) (a b : ℕ),
      S L (Multiset.replicate a q) (Multiset.replicate b q) ∧ a + b = k := by
  induction k with
  | zero => exact ⟨[], 0, 0, start, rfl⟩
  | succ k ih =>
    obtain ⟨L, a, b, h, hk⟩ := ih
    rcases step h q hq hu with hn | ⟨p, u, t, _, _, hr⟩
    · exact ⟨_, a + 1, b, hn, by omega⟩
    · exact ⟨_, a, b + 1, hr, by omega⟩

end OBP

import Rates

namespace UnknownLocations.Observed
open Cost Reverse
/-- The pointwise reverse implication and both sides of the rate identity.
The inclusion hypotheses express the sandwich for alternative machine models. -/
theorem U4 :
    (∀ z β η, Priority z β → Feed z.log → 1 ≤ β → 0 < η →
      ∃ k, 0 < k ∧ Plain (β-1+η) (solveStatic k z.log) ∧ Standalone (solveStatic k z.log)) ∧
    (∀ a, StaticAch a → Inner (1+a)) ∧
    (∀ b, Inner b → Outer b) ∧
    (∀ P : Rat → Prop, (∀ b, P b → Outer b) → (∀ b, Inner b → P b) →
      ∀ x, Lower P (x+1) ↔ Lower StaticAch x) ∧
    StaticAch (3/2) ∧ Inner (5/2) :=
  ⟨fun _ _ _ => reverse,fun _ => forward,fun _ => inner_outer,shifted_infimum,inhabited⟩
#print axioms U4
end UnknownLocations.Observed

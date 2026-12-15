import Evidence.FastGeneration
import Evidence.Readout

namespace Evidence.Band
open RealT4
noncomputable section

/-- Audit the entire plan cost for one vector, including generation.
The numerator of the selector, arithmetic, and finite loop allowance
is attached to each instruction, not supplied by the caller. -/
def events {p : ℕ} (g : ZMod p) (s : ℕ) :=
  (Fast.events (Fast.plan s g)+3+10*(s+1)+10*Fast.len s)*64*(Fast.slots s p)^5

def units (p : ℕ) (g : ZMod p) :=
  max (Fast.wideRun (p-1) g⁻¹ (fun _ => 0)).ticks
      (Fast.shortRun (p-1) g (fun _ => 0)).ticks

theorem metered {p : ℕ} [Fact p.Prime] (g : ZMod p) (x : ℕ → ℤ) (y : ℕ → ZMod p) :
    let s := p-1
    events g⁻¹ s ≤ (Fast.wideRun s g⁻¹ x).ticks ∧
    events g s ≤ (Fast.shortRun s g y).ticks ∧
    (Fast.wideRun s g⁻¹ x).ticks ≤ units p g ∧
    (Fast.shortRun s g y).ticks ≤ units p g ∧
    units p g ≤ Fast.fee s p := by
  have hs := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have wide := Fast.generation hs g⁻¹ x y
  have small := Fast.generation hs g x y
  refine ⟨wide.1,small.2.1,?_,?_,max_le (Fast.wide_ticks _ _ _) (Fast.short_ticks _ _ _)⟩
  · apply le_trans _ (le_max_left _ _)
    simp only [Fast.wideRun,Fast.output,(Fast.Net.evalZ_ok _ _).2,le_refl]
  · apply le_trans _ (le_max_right _ _)
    simp only [Fast.shortRun,Fast.output,(Fast.Net.evalP_ok _ _).2,le_refl]

end
end Evidence.Band

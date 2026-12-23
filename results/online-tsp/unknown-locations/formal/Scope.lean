import Companion
import TwoDates

namespace UnknownLocations.Observed
open Cost Reverse
open OnlineRTSP (Machine Poly)

/-- A family admits all instantiated forward controllers with their actual
wire programs. The family may also contain other behaviors. -/
def IncludesBatches (admits : Behavior → Prop) : Prop :=
  ∀ (ρ : Rat) (f : Solver) (vm : Machine) (q : Poly),
    1 ≤ ρ → Plain ρ f → Standalone f →
    (∀ a, Calendar a → Certified vm q ρ f a) → admits (batches ρ f)

/-- The flag changes only the domain on which the cost inequality is
required. Priority already requires it on calendars with at most two dates.
All remaining laws, including the reader, apply to every calendar. -/
def RatesFor (admits : Behavior → Prop) (full : Bool) (β : Rat) :=
  1 ≤ β ∧ ∃ z, admits z ∧ Priority z β ∧ Feed z.log ∧
    (full = true → ∀ a, Calendar a → z.finish a ≤ β * OPT a)

theorem sandwich {admits : Behavior → Prop} (inc : IncludesBatches admits) (full : Bool) :
    (∀ b, Inner b → RatesFor admits full b) ∧ (∀ b, RatesFor admits full b → Outer b) := by
  constructor
  · intro b h
    obtain ⟨ρ,f,vm,q,rfl,p,ok,pt,cert,pri,fe⟩ := h
    exact ⟨by grind,batches ρ f,inc ρ f vm q p ok pt cert,pri,fe,
      fun _ _ m => (from_static p ok m).2.2.2⟩
  · rintro b ⟨p,z,_,pri,fe,_⟩
    exact ⟨p,z,pri,fe⟩

theorem both_domains {admits : Behavior → Prop} (inc : IncludesBatches admits) (x : Rat) :
    (Lower (RatesFor admits true) (x+1) ↔ Lower StaticAch x) ∧
    (Lower (RatesFor admits false) (x+1) ↔ Lower StaticAch x) := by
  have shift (u : Bool) := shifted_infimum _ (sandwich inc u).2 (sandwich inc u).1 x
  exact ⟨shift true,shift false⟩

/-- Membership and the two endpoint comparisons for a concrete family
defined by implemented forward machines. No motion is inferred from Feed. -/
def Implemented (z : Behavior) :=
  ∃ (ρ : Rat) (f : Solver) (vm : Machine) (q : Poly),
    z = batches ρ f ∧ 1 ≤ ρ ∧ Plain ρ f ∧ Standalone f ∧
    ∀ a, Calendar a → Certified vm q ρ f a

theorem implemented_includes : IncludesBatches Implemented :=
  fun ρ f vm q p ok pt cert => ⟨ρ,f,vm,q,rfl,p,ok,pt,cert⟩

theorem implemented_infima (x : Rat) :
    (Lower (RatesFor Implemented true) (x+1) ↔ Lower StaticAch x) ∧
    (Lower (RatesFor Implemented false) (x+1) ↔ Lower StaticAch x) :=
  both_domains implemented_includes x

#print axioms sandwich
#print axioms both_domains
#print axioms implemented_infima
end UnknownLocations.Observed

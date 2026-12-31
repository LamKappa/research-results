import BOne.TicketIndex

/-! Both directories are constructed from the same sequence of
original indices. Neither lookup interface is supplied for free. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Interval
open Word3 Word3.Ram BOne.Arrays Finset
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {N d M T : X → ℕ} {f g : (x : X) → Fin (N x) → ℕ}

def space (N d : X → ℕ) (x : X) := 2*Interval.words N d x
def price (N d T : X → ℕ) (x : X) := 2*rows N d x + T x

theorem Data.use (p : Data C N d f g) (m : NatFast C M)
    {u : (x : X) → Fin (M x) → ℤ}
    (body : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Stored E (N ∘ π) (d ∘ π) (fun y => f (π y)) (fun y => g (π y)) →
      Adds E (fun _ => 0) (T ∘ π) (M:=M ∘ π) (fun y => u (π y))) :
    Adds C (space N d) (price N d T) u := by
  have cmd : Adds C (fun x => 0+Interval.words N d x+Interval.words N d x)
      (fun x => rows N d x + (rows N d x+T x)) u := by
    refine p.blank.input.use (S:=fun x => 0+Interval.words N d x)
      (T:=fun x => rows N d x+T x) ((NatFast.const C 0).add p.words) m ?_
    intro Y E π e a
    refine (p.pull e).input.use (S:=fun _ => 0) (T:=T ∘ π)
      (NatFast.const E 0) (e.nat m) ?_
    intro Z H ρ i b
    exact body (e.chain i) ⟨p.pull (e.chain i),a.pull i,b⟩
  exact cmd.enlarge (fun _ => by simp [space,two_mul])
    (fun _ => by simp [price,two_mul,add_assoc])

end BOne.Interval

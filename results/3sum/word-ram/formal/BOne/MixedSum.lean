import BOne.MixedRead
import BOne.VariableGrid

/-! A linear total over a product of fibres, including the address
decoding cost. No incomplete code is used as a valid record. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace BOne.Mixed
open Word3 Word3.Ram BOne.Arrays
variable {X A : Type} [Fintype A] (F : A → Type) [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    {C : Context X} {d : X → ℕ} {v : (x : X) → Fin (d x) → A}

theorem eval (w : Width C d) (h : Series C v)
    {f : (x : X) → Family F (v x) → ℤ}
    (access : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      ∀ i : (y : Y) → Family F (v (π y)),
        Series E (N:=d ∘ π) (fun y => pair F (v (π y)) (i y)) →
          Ram.Fast E (fun y => f (π y) (i y))) :
    Linear C (fun x => width F (v x)) (fun x => ∑ j, f x j) := by
  refine Linear.change (Resolve.signed_sum (f:=fun x i => f x (vectors F (v x) i))
    (width_read F w h) ?_) (fun x => Equiv.sum_comp (vectors F (v x)) (f x))
  intro Y E π e j hj
  exact access e (fun y => vectors F (v (π y)) (j y)) (lift F (w.pull e) (h.pull e) hj)

end BOne.Mixed

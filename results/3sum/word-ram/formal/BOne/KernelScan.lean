import BOne.ShellRead
import BOne.Readback

/-! One paid scan over all displacements. The signed value is
computed by the transposed identity, including cancellation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace BOne.Shell
open Word3 Word3.Ram BOne.Arrays
variable {X V K : Type} {C : Context X} {J : ℕ} {d : X → ℕ}
    {i : (x : X) → Shape J (d x)}

theorem kernel_read (b : ℕ) (w : Width C d) (h : Series C (N:=d) i) :
    Linear C (count J d) (fun x => kernel (b*d x) (i x)) := by
  let t := fun x (j : Shape J (d x)) =>
    if reduced j < b*d x then ∏ k, row (i x k) (j k) else 0
  refine Linear.change (sum_grid (v:=t) (Equiv.refl _) (Nat.succ_pos _) w ?_)
    (fun x => (transpose _ _).symm)
  intro Y E π e j hj
  have r : Tests E (fun y => reduced (j y) < b*d (π y)) :=
    (reduced_read (w.pull e) hj).lt (e.nat (w.left b).read)
  exact Ram.Fast.ite r (product_map (w.pull e) ((h.pull e).pair hj) (Function.uncurry row))
    (.const E 0)

open BOne.Flag
variable [Field K] [AddCommGroup V] [Module K V] [Fintype V]

theorem gains (g : Change K V J) (b : ℕ) (w : Width C d) :
    Made C (Fintype.equivFin (Grid V J)) d (fun x => Fintype.card (Grid V J)^d x)
      (fun x => Fintype.card (Grid V J)^d x * (count J d x + 1))
      (fun x => Names.gain g (b*d x)) := by
  refine Eval.made (L:=count J d) _ ?_ w
  intro Y E π e j hj
  have i := unpack (Fintype.equivFin (Grid V J)) Fintype.card_pos (w.pull e) j hj
  exact kernel_read b (w.pull e) (i.map (depth g).rank)

end BOne.Shell

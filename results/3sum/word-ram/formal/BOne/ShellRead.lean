import BOne.OneWord
import BOne.Shell

/-! Exact integer layer multipliers by enumeration of all shapes.
This separate payment is included for every requested layer. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
namespace BOne.Shell
open Word3 Word3.Ram BOne.Arrays
variable {X : Type} {C : Context X} {J b : ℕ} {d : X → ℕ}
    {i j : (x : X) → Shape J (d x)}

theorem reduced_read (w : Width C d) (h : Series C (N:=d) i) :
    NatFast C (fun x => reduced (i x)) :=
  NatFast.sum (f:=fun x k => gap (i x k) - 1) w.read w.short.tiny fun e k hk =>
    h.get e k hk (fun a => gap a - 1)

theorem term_read (w : Width C d) (h : Series C (N:=d) i) (k : Series C (N:=d) j) :
    Ram.Fast C (fun x => term (i x) (j x)) :=
  product_map w (h.pair k) (Function.uncurry step)

def count (J : ℕ) (d : X → ℕ) (x : X) := (J+1)^d x
def cost (J : ℕ) (d : X → ℕ) (x : X) := count J d x + 1

theorem coeff_read (b : ℕ) (w : Width C d) (h : Series C (N:=d) i) :
    Scalar C (fun _ => 1) (cost J d) (fun x => coeff (b*d x) (i x)) := by
  refine scalar (L:=count J d) ?_
  intro Y E π e
  refine sum_grid (v:=fun y (j : Shape J (d (π y))) =>
    if reduced j < b*d (π y) then term j (i (π y)) else 0)
    (Equiv.refl _) (Nat.succ_pos _) (w.pull e) ?_
  intro Z H ρ k j hj
  have p := e.chain k
  have t : Tests H (fun z => reduced (j z) < b*d (π (ρ z))) :=
    (reduced_read (w.pull p) hj).lt ((p.nat (w.left b).read))
  exact Ram.Fast.ite t (term_read (w.pull p) hj (h.pull p)) (.const H 0)

end BOne.Shell

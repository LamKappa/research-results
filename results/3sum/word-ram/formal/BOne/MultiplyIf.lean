import BOne.OneWord

/-! An integer multiplier computed by a charged procedure.
For zero the program writes a zero vector. Only the nonzero branch
needs a procedure for the instance-dependent body. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N S T W L : X → ℕ} {a : X → ℤ}

def weighted (a : X → ℤ) {N : X → ℕ}
    (f : (x : X) → a x ≠ 0 → Fin (N x) → ℤ) (x : X) (i : Fin (N x)) :=
  if e : a x ≠ 0 then a x * f x e i else 0

theorem by_sign {f : (x : X) → a x ≠ 0 → Fin (N x) → ℤ}
    (n : NatFast C N) (z : Ram.Fast C a)
    (body : Paid (C.under fun x => a x ≠ 0) (S ∘ Subtype.val) (T ∘ Subtype.val)
      (M:=N ∘ Subtype.val) (fun y => f y.val y.property)) :
    Paid C (fun x => N x+S x) (fun x => T x+N x) (weighted a f) := by
  have iszero : Tests C (fun x => a x = 0) := z.eq (.const _ 0)
  refine Paid.cases (P:=fun x => a x ≠ 0) iszero.not ?_ ?_
  · have u := C.enter (fun x => a x ≠ 0)
    exact (body.multiply (u.nat n) (u.value z)).replace fun y _ =>
      by simp only [weighted,dite_eq_left y.property]
  · have u := C.enter (fun x => ¬ a x ≠ 0)
    refine Paid.enlarge (S:=N ∘ Subtype.val) (T:=N ∘ Subtype.val) ?_
      (fun _ => Nat.le_add_right ..) (fun _ => Nat.le_add_left ..)
    refine paid (u.nat n) ?_
    intro Y E π e i _
    exact (Ram.Fast.const E 0).change fun y => by simp only [weighted,dite_eq_right (π y).property]

theorem weighted_run {f : (x : X) → a x ≠ 0 → Fin (N x) → ℤ}
    (n : NatFast C N) (s : NatFast C S) (z : Scalar C W L a)
    (body : Paid (C.under fun x => a x ≠ 0) (S ∘ Subtype.val) (T ∘ Subtype.val)
      (M:=N ∘ Subtype.val) (fun y => f y.val y.property)) :
    Paid C (fun x => N x+S x+W x) (fun x => L x+(T x+N x)) (weighted a f) := by
  refine Scalar.bind z (W:=fun x => N x+S x) (L:=fun x => T x+N x) (n.add s) ?_
  intro Y E π e u
  exact by_sign (a:=a ∘ π) (N:=N ∘ π) (S:=S ∘ π) (T:=T ∘ π)
    (f:=fun y => f (π y)) (e.nat n) u (body.pull (restrict e _))

end BOne.Arrays

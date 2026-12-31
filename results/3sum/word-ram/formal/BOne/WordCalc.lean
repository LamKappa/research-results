import BOne.ScalarCall

/-! Each menu coefficient is produced on demand by the finite
extension search and multiplication program at the tested dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace BOne.MenuCode
open Word3 Word3.Ram Word3.Rank Word3.Rank.FieldRam
variable {X : Type} {C : Ram.Context X} {p K : ℕ} [hp : Fact p.Prime]
  {d j : X → ℕ}

def compute (hj : ∀ x, j x < FieldRam.length p (d x) K) (a : ℕ) :
    Scalar.Calc (args (scale p K ∘ d) (fun _ => scale_two K _) d j a)
      (fun x => atWord p (d x) K (j x)) :=
  let A := args (scale p K ∘ d) (fun _ => scale_two K _) d j a
  let n : Scalar.Calc A d := Scalar.Calc.reg A a 1 (Nat.lt_add_of_pos_right (by decide))
    (fun _ _ h => h.1) (fun x => by rw [pow_one];exact dimension_le K (d x))
  let l : Scalar.Calc A j := Scalar.Calc.reg A (a+1) 3 (Nat.lt_succ_self _)
    (fun _ _ h => h.2) (fun x => (hj x).le.trans (length_bound K (d x)))
  let f := Scalar.setup p K n (fun _ => le_rfl)
  have pos : ∀ x, 0 < d x := fun x => Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (hj x))
  let z := l.div n
  f.coeffCode f.searchCode (z.div f.size)
    (z.mod f.size (fun _ => Nat.pow_pos hp.out.pos)) (l.mod n pos)

omit hp in
theorem budget (p K : ℕ) (h : Width C d) :
    Tiny C.n (scale p K ∘ d) :=
  ((Tiny.const _ (2*p+p^(2*K+1))).mul (h.short.tiny.add (Tiny.const _ 1))).of_le
    (fun _ => scale_linear ..)

theorem entry (hd : Width C d) (h : NatFast C j) (hj : ∀ x, j x < FieldRam.length p (d x) K) :
    NatFast C (fun x => atWord p (d x) K (j x)) :=
  scalar_call hd.read h (budget p K hd) (fun _ => scale_two K _) (compute hj)

end BOne.MenuCode

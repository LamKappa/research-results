import Word3.IntegerTable
import Mathlib.Algebra.BigOperators.Fin

/-! Contract the leading rank digits without padding the full input.
The only padded vectors on the left side of 'split' have the suffix
length. This identity is over integers and permits arbitrary arrays. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
open scoped Classical
namespace BOne.Prefix
open Finset Word3 Word3.IntegerTable Word3.Denom

variable {A B C X Y Z I : Type} {r a b : ℕ}
  [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]

private theorem move_sums (f : A → X → B → Y → I → ℤ) :
    (∑ a, ∑ x, ∑ b, ∑ y, ∑ i, f a x b y i) =
    ∑ i, ∑ x, ∑ y, ∑ a, ∑ b, f a x b y i := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_prod_type' (fun a b => ∑ y, ∑ i, f a x b y i), sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]

def compress (M : Kron.Mat r) (f : A ↪ Fin r) (t : Kron.Index r a)
    (x : (Fin (a+b) → A) → ℤ) (u : Fin b → A) : ℤ :=
  ∑ v : Fin a → A, (∏ j, M (t j) (f (v j))) * x (Fin.append v u)

def slice (M : Kron.Mat r) (f : A ↪ Fin r) (t : Kron.Index r a)
    (x : (Fin (a+b) → A) → ℤ) : Kron.Vec r b :=
  pad (spread f b) (compress M f t x)

variable (S : Square A C B r)

def lead (t : Kron.Index r a) (z : Fin a → C) : ℤ :=
  ∏ j, S.out (S.ic (z j)) (t j)

def tailSum (t : Kron.Index r a) (x : (Fin (a+b) → A) → ℤ) (y : (Fin (a+b) → B) → ℤ)
    (c : Fin b → C) : ℤ :=
  Kron.contract S.left S.right S.out (slice S.left S.ia t x) (slice S.right S.ib t y)
    (spread S.ic b c)

def coeff (x : Fin a → A) (z : Fin a → C) (y : Fin a → B) : ℤ :=
  ∏ j, Kron.entry S.left S.right S.out (S.ic (z j)) (S.ia (x j)) (S.ib (y j))

omit [Fintype A] [Fintype B] [Fintype C] in
theorem head_eq (x : Fin a → A) (z : Fin a → C) (y : Fin a → B) :
    coeff S x z y = ∑ t : Kron.Index r a, lead S t z *
      (∏ j, S.left (t j) (S.ia (x j))) * (∏ j, S.right (t j) (S.ib (y j))) := by
  simp only [coeff,Kron.entry,lead,Fintype.prod_sum,prod_mul_distrib]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem coeff_append (x : Fin a → A) (z : Fin a → C) (y : Fin a → B)
    (u : Fin b → A) (c : Fin b → C) (v : Fin b → B) :
    coeff S (Fin.append x u) (Fin.append z c) (Fin.append y v) =
      coeff S x z y * coeff S u c v := by
  unfold coeff
  rw [Fin.prod_univ_add]
  simp

omit [Fintype C] in
theorem split (x : (Fin (a+b) → A) → ℤ) (y : (Fin (a+b) → B) → ℤ)
    (z : Fin a → C) (c : Fin b → C) :
    (∑ t : Kron.Index r a, lead S t z * tailSum S t x y c) =
      Kron.contract S.left S.right S.out
        (pad (spread S.ia (a+b)) x) (pad (spread S.ib (a+b)) y)
        (spread S.ic (a+b) (Fin.append z c)) := by
  rw [doubled]
  change _ = ∑ x', ∑ y', coeff S x' (Fin.append z c) y' * (x x' * y y')
  conv_rhs =>
    rw [←Equiv.sum_comp (Fin.appendEquiv a b (α:=A)),Fintype.sum_prod_type]
    arg 2
    ext xa
    arg 2
    ext xb
    rw [←Equiv.sum_comp (Fin.appendEquiv a b (α:=B)),Fintype.sum_prod_type]
  have he {T : Type} (a' : Fin a → T) (b' : Fin b → T) :
      (Fin.appendEquiv a b) (a',b') = Fin.append a' b' := rfl
  simp only [he,coeff_append]
  conv_rhs =>
    arg 2
    ext xa
    arg 2
    ext xb
    arg 2
    ext ya
    arg 2
    ext yb
    rw [head_eq]
    simp only [sum_mul]
  conv_lhs =>
    simp only [tailSum,slice,doubled,compress,sum_mul,mul_sum]
  symm
  rw [move_sums]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y' _ => sum_congr rfl fun x' _ => ?_
  unfold coeff
  ring

end BOne.Prefix

import BOne.Cells

/-! Transpose the definition of a tail cell before doing any grouping.
A site pair supplies exactly one high-source coordinate and one front
colour, even if an input entry is zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Cells
open Finset
variable {H E U C : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  [AddCommGroup C] (D : Cells H E U C) (T : Shifts H E U C)

def address (x y : Site H E) : Pt H E U := ((x+y,D.a T x + D.b T y),y.1)
def contribution (x y : Site H E) (t : C) : ℤ :=
  if D.left T x + D.right T y = t then D.A x * D.B y else 0

variable [Fintype H] [Fintype E] [Fintype U]

omit [Fintype H] [Fintype E] in
theorem select_color (L : Pt H E U → ℤ) (t : C) (z y : Site H E) :
    ∑ u : U, L ((z,u),y.1) * (if D.a T (z-y) + D.b T y = u ∧
          D.left T (z-y) + D.right T y = t then D.A (z-y) * D.B y else 0) =
      L (D.address T (z-y) y) * D.contribution T (z-y) y t := by
  rw [Fintype.sum_eq_single (D.a T (z-y)+D.b T y)]
  · simp [address,contribution]
  · intro u h
    simp [Ne.symm h]

theorem weighted_vector (L : Pt H E U → ℤ) (t : C) :
    ∑ q, L q * D.vector T t q =
      ∑ x, ∑ y, L (D.address T x y) * D.contribution T x y t := by
  have localSum (z : Site H E) :
      (∑ u : U, ∑ v : H, L ((z,u),v) * D.vector T t ((z,u),v)) =
      ∑ y : Site H E, L (D.address T (z-y) y) * D.contribution T (z-y) y t := by
    rw [sum_comm,Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    unfold vector
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => D.select_color T L t z (v,j)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [localSum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl

variable {O V K : Type} [Field K] [AddCommGroup V] [Module K V] {s J : ℕ}

theorem box_sum (N : Names (Pt H E U) O (Fin s → BOne.Flag.Grid V J))
    (g : BOne.Flag.Change K V J) (i : Shell.Shape J s) (t : C) (key : Names.Keys O V i) :
    N.box g i (D.vector T t) key =
      ∑ x, ∑ y, (if N.key g i (D.address T x y) = key then (1:ℤ) else 0) *
        D.contribution T x y t := by
  have h := D.weighted_vector T (fun q => if N.key g i q = key then 1 else 0) t
  simpa only [Names.box,ite_mul,one_mul,zero_mul] using h

end BOne.Cells

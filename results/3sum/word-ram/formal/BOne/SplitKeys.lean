import BOne.Cells

/-! A separable view. The old row and the new high source coordinate
are known from the view alone. Everything else is the sum of one
function of the missing bits and one function of the view. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne

variable {H E U C : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]

structure SplitKeys (H E U M Z : Type) where
  row : Z → Ax H E U
  source : Z → H
  l : M → Ax H E U
  l₀ : M → H
  r : Z → Ax H E U
  r₀ : Z → H

namespace SplitKeys
open Finset
variable {M Z : Type} (L : SplitKeys H E U M Z) (D : Cells H E U C) (T : Shifts H E U C)

def old (m : M) (z : Z) : Pt H E U := (L.row z,L.l₀ m + L.r₀ z)
def new (m : M) (z : Z) : Pt H E U := (L.l m + L.r z,L.source z)
def leftDelta (m : M) : Pt H E U := (L.l m, -L.l₀ m)
def rightDelta (z : Z) : Pt H E U := (L.r z - L.row z, L.source z - L.r₀ z)

theorem difference (m : M) (z : Z) :
    L.leftDelta m + L.rightDelta z = L.new m z - L.old m z := by
  simp only [old,new,leftDelta,rightDelta,Prod.mk_add_mk,Prod.mk_sub_mk]
  exact Prod.ext (by dsimp;abel) (by dsimp;abel)

theorem distinct (m : M) (z : Z) :
    L.leftDelta m ≠ -L.rightDelta z ↔ L.new m z ≠ L.old m z := by
  apply not_congr
  rw [←add_eq_zero_iff_eq_neg, difference,sub_eq_zero]

def y (z : Z) (j : E) : Site H E := (L.source z,j)

def lhs (m : M) (x : Site H E) : Ax H E U × C :=
  ((x,D.a T x) - L.l m,(D.F x).2 + T.last (L.leftDelta m))

def rhs (z : Z) (j : E) : Ax H E U × C :=
  (L.r z - (L.y z j,D.b T (L.y z j)),
   (D.D (L.row z).1).2 - (D.G (L.y z j)).2 - T.last (L.rightDelta z))

/-- The complete common key is tested before checking the actual tag.
The two columns are indexed by different local data. -/
def ok (m : M) (z : Z) (j : E) (x : Site H E) : Prop :=
  L.lhs D T m x = L.rhs D T z j ∧ L.leftDelta m ≠ -L.rightDelta z

theorem key_equation (m : M) (z : Z) (j : E) (x : Site H E) :
    L.lhs D T m x = L.rhs D T z j ↔
     (x = (L.new m z).1.1 - L.y z j ∧
      D.a T x + D.b T (L.y z j) = (L.new m z).1.2) ∧
      (D.F x).2 + (D.G (L.y z j)).2 + T.last (L.new m z) = D.field T (L.old m z) := by
  have base {a b c d : Ax H E U} : a - b = c - d ↔ a + d = b + c := by
    rw [sub_eq_iff_eq_add,←eq_sub_iff_add_eq,show c - d + b = b+c-d by abel]
  have tailEq {f g c : C} :
      f + T.last (L.leftDelta m) = c - g - T.last (L.rightDelta z) ↔
      f + g + T.last (L.new m z) = c + T.last (L.old m z) := by
    rw [←sub_eq_iff_eq_add,add_sub_assoc,←map_sub,←difference,map_add]
    constructor <;> intro h
    · rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq] at h
      rw [show f + g + (T.last (L.leftDelta m) + T.last (L.rightDelta z)) =
        f + T.last (L.leftDelta m) + T.last (L.rightDelta z) + g by abel,h]
    · rw [eq_sub_iff_add_eq]
      rw [eq_sub_iff_add_eq]
      exact (by abel : f + T.last (L.leftDelta m) + T.last (L.rightDelta z) + g =
        f + g + (T.last (L.leftDelta m) + T.last (L.rightDelta z))).trans h
  unfold lhs rhs
  rw [Prod.mk.injEq,base,tailEq,Prod.ext_iff]
  simp only [Prod.fst_add,Prod.snd_add,eq_sub_iff_add_eq,Cells.field,old,new]

theorem match_iff (m : M) (z : Z) (j : E) (x : Site H E) :
    L.ok D T m z j x ↔
      x = (L.new m z).1.1 - L.y z j ∧
      (D.a T x + D.b T (L.y z j) = (L.new m z).1.2 ∧
       D.left T x + D.right T (L.y z j) = D.field T (L.old m z)) ∧
      L.new m z ≠ L.old m z := by
  rw [ok,key_equation,distinct]
  by_cases hx : x = (L.new m z).1.1 - L.y z j
  · subst x
    by_cases hf : D.a T ((L.new m z).1.1 - L.y z j) + D.b T (L.y z j) = (L.new m z).1.2
    · rw [D.last_eq T _ _ _ hf]
      simp only [true_and, hf]
      rfl
    · simp [hf]
  · simp [hx]

variable [Fintype H] [Fintype E]

def lookup (m : M) (z : Z) : ℤ :=
  ∑ j : E, ∑ x : Site H E, if L.ok D T m z j x then D.A x * D.B (L.y z j) else 0

theorem lookup_eq (m : M) (z : Z) (hd : L.new m z ≠ L.old m z) :
    L.lookup D T m z = D.vector T (D.field T (L.old m z)) (L.new m z) := by
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single ((L.new m z).1.1 - L.y z j)]
  · simp [match_iff,hd]; rfl
  · intro x hx
    exact ite_eq_right (fun h => hx ((L.match_iff D T _ _ _ _).mp h).1)

end SplitKeys
end BOne

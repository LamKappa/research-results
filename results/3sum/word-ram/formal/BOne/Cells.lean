import BOne.Physical
import Mathlib.Tactic.Abel

/-! B1 (1)–(3) and the separation of the two additive shifts.
The point includes the target's site, its front colour, and the
high coordinate of the right factor. Colours are only addresses.
All measured answers, including cancellations, are integers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne

abbrev Pt (H E U : Type) := ((H × E) × U) × H
abbrev Site (H E : Type) := H × E
abbrev Ax (H E U : Type) := Site H E × U

structure Cells (H E U C : Type) where
  F : Site H E → U × C
  G : Site H E → U × C
  D : Site H E → U × C
  A : Site H E → ℤ
  B : Site H E → ℤ

structure Shifts (H E U C : Type) [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup U] [AddCommGroup C] where
  linear : Site H E →+ U
  offset : U
  last : Pt H E U →+ C

namespace Cells
open Shell BOne.Flag Finset
variable {H E U C : Type} [AddCommGroup H] [AddCommGroup E]
  [AddCommGroup U] [AddCommGroup C]
  (d : Cells H E U C) (T : Shifts H E U C)

def a (x : Site H E) := (d.F x).1 + T.linear x
def b (y : Site H E) := (d.G y).1 + T.linear y + T.offset
def c (z : Site H E) := (d.D z).1 + T.linear z + T.offset

def request (z : Site H E) (y : H) : Pt H E U := ((z,d.c T z),y)
def field (p : Pt H E U) := (d.D p.1.1).2 + T.last p

def left (x : Site H E) : C := (d.F x).2 + T.last ((x,d.a T x),0)
def right (y : Site H E) : C := (d.G y).2 + T.last ((y,d.b T y),y.1)

theorem front_eq (z y : Site H E) :
    d.a T (z-y) + d.b T y = d.c T z ↔ (d.F (z-y)).1 + (d.G y).1 = (d.D z).1 := by
  have e : d.a T (z-y) + d.b T y =
      (d.F (z-y)).1 + (d.G y).1 + T.linear z + T.offset := by
    unfold a b
    rw [map_sub]
    abel
  rw [e,c,add_left_inj,add_left_inj]

/-- A genuine supplier point. This identity also applies when the
receiver and supplier are different. -/
theorem last_eq (z y : Site H E) (u : U)
    (h : d.a T (z-y) + d.b T y = u) :
    d.left T (z-y) + d.right T y =
      (d.F (z-y)).2 + (d.G y).2 + T.last ((z,u),y.1) := by
  unfold left right
  rw [add_add_add_comm,← map_add]
  simp only [Prod.mk_add_mk,sub_add_cancel,zero_add,h]

theorem both_eq (z y : Site H E) :
    (d.a T (z-y) + d.b T y = d.c T z ∧
     d.left T (z-y) + d.right T y = d.field T (d.request T z y.1)) ↔
    d.F (z-y) + d.G y = d.D z := by
  by_cases h : d.a T (z-y) + d.b T y = d.c T z
  · rw [d.last_eq T _ _ _ h]
    rw [d.front_eq T]
    unfold field request
    exact ⟨fun e => Prod.ext e.1 (add_right_cancel e.2),
      fun e => ⟨congrArg Prod.fst e,congrArg (fun v : U × C => v.2 + T.last ((z,d.c T z),y.1)) e⟩⟩
  · have hn : d.F (z-y) + d.G y ≠ d.D z :=
      fun e => h ((d.front_eq T _ _).mpr (congrArg Prod.fst e))
    simp [h,hn]

variable [Fintype E]
def raw (z : Site H E) (y : H) : ℤ :=
  ∑ j : E, if d.F (z-(y,j)) + d.G (y,j) = d.D z
    then d.A (z-(y,j)) * d.B (y,j) else 0

/-- Tail vector at a point before signed grouping. -/
def vector (t : C) (p : Pt H E U) : ℤ :=
  ∑ j : E, let y := (p.2,j); let x := p.1.1-y
    if d.a T x + d.b T y = p.1.2 ∧ d.left T x + d.right T y = t
    then d.A x * d.B y else 0

theorem read_request (z : Site H E) (y : H) :
    d.vector T (d.field T (d.request T z y)) (d.request T z y) = d.raw z y := by
  refine sum_congr rfl fun j _ => ?_
  change (if d.a T (z-(y,j)) + d.b T (y,j) = d.c T z ∧
              d.left T (z-(y,j)) + d.right T (y,j) = d.field T (d.request T z y)
           then d.A (z-(y,j)) * d.B (y,j) else 0) = _
  simp only [d.both_eq T z (y,j)]

variable {W O K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype H] [Fintype U] [Fintype V] {J s n : ℕ}

theorem restore (R : Encoding (Pt H E U) W O (Fin s → Grid V J)) (g : Change K V J)
    (hn : 0 < n) (z : Site H E) (y : H) :
    let p := d.request T z y
    let v := d.vector T (d.field T p)
    R.names.folded g n v p - R.correction g n v p = d.raw z y :=
  (R.recovered g hn _ _).trans (d.read_request T z y)

end Cells
end BOne

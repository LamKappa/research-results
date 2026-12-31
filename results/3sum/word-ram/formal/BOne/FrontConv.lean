import BOne.Partial
import Word3.Contraction

/-! The supplier score at an arbitrary front prefix as a convolution
over position and front colour. On the left every completion is present.
The right uses the single zero-padded address of the tested prefix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Score
open Finset Word3.Transform Word3.Contraction
variable {H E U C F : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
    (D : Cells H E U C) (P : Shifts H E U C) (π : U →+ U)

def post (q : Pt H E U) (j : E) :=
  let y := (q.2,j)
  π (D.a P (q.1.1-y) + D.b P y) = π q.1.2

def left (x : H) (i : E × U) : ℚ :=
  if π (D.a P (x,i.1)) = π i.2 then 1 else 0

def right (y : H) (j : E) : E × U := (j,π (D.b P (y,j)))
def low (q : Pt H E U) : E × U := (q.1.1.2,q.1.2)
def high (q : Pt H E U) : H := q.1.1.1-q.2

theorem unique (ππ : ∀ u, π (π u) = π u) (q : Pt H E U) (j : E) :
    left D P π (high q) (low q-right D P π q.2 j) =
      if post D P π q j then 1 else 0 := by
  simp only [left,low,right,high,post,Prod.mk_sub_mk,map_sub,map_add,ππ,
    eq_sub_iff_add_eq]
  rfl

variable [Fintype E] [Fintype U] [DecidableEq E] [DecidableEq U] [Fintype F]
  (K : Kernel (E × U) F (·+·))

def evalLeft (x : H) (w : F) : ℚ :=
  forward K (left D P π x) w
def evalRight (y : H) (w : F) : ℚ := ∑ j, K.input w (right D P π y j)

theorem supplier (ππ : ∀ u, π (π u) = π u) (q : Pt H E U) :
    (∑ j : E, if post D P π q j then (1:ℚ) else 0) =
    ∑ w, evalLeft D P π K (high q) w * evalRight D P π K q.2 w * K.out (low q) w := by
  have h := K.reduce id (right D P π q.2) (left D P π (high q)) (fun _ => 1) (low q)
  simp only [Kernel.apply,id_eq,one_mul,mul_one] at h
  unfold evalLeft evalRight forward
  rw [h,sum_comm (s:=univ (α:=E × U))]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single (low q-right D P π q.2 j)]
  · rw [sub_add_cancel,ite_eq_left rfl,unique D P π ππ]
  · intro i hi
    exact ite_eq_right (fun he => hi (eq_sub_iff_add_eq.mpr he))

end BOne.Score

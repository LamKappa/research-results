import BOne.DenseSum
import Word3.Transforms

/-! Feed a signed table to any additive tail transform. A left or right
site produces only one nonzero front index. The inputs to the subsequent
bilinear computation are compact arrays of front-indexed sites. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Cells
open Finset Word3.Transform
variable {H E U C W : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  [AddCommGroup C] [DecidableEq C] [Fintype W]
  (D : Cells H E U C) (T : Shifts H E U C) (K : Kernel C W (· + ·))

def merge (a b : Ax H E U) : Pt H E U := (a+b,b.1.1)

def xform (w : W) (a : Ax H E U) : ℚ :=
  if a.2 = D.a T a.1 then D.A a.1 * K.input w (D.left T a.1) else 0
def yform (w : W) (a : Ax H E U) : ℚ :=
  if a.2 = D.b T a.1 then D.B a.1 * K.input w (D.right T a.1) else 0

variable [Fintype H] [Fintype E] [Fintype U]

def bilinear (G : Pt H E U → ℚ) (w : W) :=
  ∑ a : Ax H E U, ∑ b : Ax H E U,
    G (merge a b) * D.xform T K w a * D.yform T K w b

theorem biased (G : Pt H E U → ℚ) (w : W) :
    D.bilinear T K G w =
    ∑ x, ∑ y, G (D.address T x y) *
      ((D.A x:ℚ) * D.B y *
        (K.input w (D.left T x) * K.input w (D.right T y))) := by
  unfold bilinear
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (D.a T x)]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single (D.b T y)]
    · simp only [xform,yform,ite_true,merge,Prod.mk_add_mk,address]
      ring
    · intro u hu
      simp [yform,hu]
  · intro u hu
    simp [xform,hu]

theorem aggregate (G : Pt H E U → ℤ) (t : C) :
    (∑ q, G q * D.vector T t q : ℤ) =
      (∑ w, D.bilinear T K (fun q => (G q:ℚ)) w * K.out t w : ℚ) := by
  rw [weighted_vector]
  simp only [Int.cast_sum,biased,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=univ (α:=W))]
  refine sum_congr rfl fun y _ => ?_
  have h := K.eqn (D.left T x) (D.right T y) t
  calc
    _ = (G (D.address T x y):ℚ) * (D.A x * (D.B y:ℚ)) *
       (∑ i, K.input i (D.left T x) * K.input i (D.right T y) * K.out t i) := by
      rw [h]
      by_cases he : D.left T x + D.right T y = t <;> simp [contribution,he]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by ring

variable {O V K' : Type} [Field K'] [AddCommGroup V] [Module K' V] {s J : ℕ}
theorem box_frequency (N : Names (Pt H E U) O (Fin s → BOne.Flag.Grid V J))
    (g : BOne.Flag.Change K' V J) (i : Shell.Shape J s) (t : C) (key : Names.Keys O V i) :
    (N.box g i (D.vector T t) key : ℚ) =
      ∑ w, D.bilinear T K (fun q => if N.key g i q = key then 1 else 0) w * K.out t w := by
  have h := D.aggregate T K (fun q => if N.key g i q = key then 1 else 0) t
  simp only [ite_mul,one_mul,zero_mul,Int.cast_ite,Int.cast_one,Int.cast_zero] at h
  exact h

end BOne.Cells

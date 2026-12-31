import BOne.Layer
import BOne.Frequency

/-! The single bit-level table multiplies both arbitrary input arrays.
A grouping permutation reorders all three legs. It depends on the layer
but is independent of the values of the two source arrays. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 420000
open scoped Classical
namespace BOne.Round
open Finset Shell BOne.Flag Word3.Transform

variable {J m b s : ℕ} {H E U C V K O W F : Type} [AddCommGroup H] [AddCommGroup E]
  [AddCommGroup U] [AddCommGroup C] [Field K] [AddCommGroup V] [Module K V]

abbrev Long (H E U : Type) (s : ℕ) := Ax (Fin s → H) (Fin s → E) (Fin s → U)
def positions (H E U : Type) (s : ℕ) : Long H E U s ≃ (Fin s → Ax H E U) where
  toFun r i := ((r.1.1 i,r.1.2 i),r.2 i)
  invFun := axis
  left_inv _ := rfl
  right_inv _ := rfl

def arrange (i : Shape J (J*m)) :
    Long H E U (J*m) ≃ (Fin m → Fin J → Ax H E U) :=
  (positions H E U (J*m)).trans (chunk i _)

variable (R : Encoding (Pt H E U) W O (Grid V J)) (g : Change K V J)

def coeffs (x : Fin J → Ax H E U) (o : Letters O V J b) (y : Fin J → Ax H E U) : ℚ :=
  (array R.names g Cells.merge x o y : ℚ)

def readAt (hb : b ≤ J) (i : Shape J (J*m)) (hi : coeff (b*(J*m)) i ≠ 0)
    (p : Pt (Fin (J*m) → H) (Fin (J*m) → E) (Fin (J*m) → U)) :=
  output R.names g hb i hi (points (J*m) p)

theorem joint (hb : b ≤ J) (i : Shape J (J*m)) (hi : coeff (b*(J*m)) i ≠ 0)
    (p : Pt (Fin (J*m) → H) (Fin (J*m) → E) (Fin (J*m) → U))
    (x y : Long H E U (J*m)) :
    ∏ l, coeffs R g (arrange i x l) (readAt R g hb i hi p l) (arrange i y l) =
    if (R.blocks (J*m)).names.key g i (Cells.merge x y) = (R.blocks (J*m)).names.key g i p
    then (1:ℚ) else 0 := by
  have e := factor R.names g Cells.merge hb i hi (points _ p) (positions H E U _ x)
    (positions H E U _ y)
  have he := congrArg (fun z : ℤ => (z : ℚ)) e
  simp only [Int.cast_prod,Int.cast_ite,Int.cast_one,Int.cast_zero] at he
  exact he

variable [Fintype H] [Fintype E] [Fintype U] [Fintype F] [DecidableEq C]

def multiply {X Y Q : Type} [Fintype X] [Fintype Y] (A : X → Q → Y → ℚ) (o : Fin m → Q)
    (L : (Fin m → X) → ℚ) (R : (Fin m → Y) → ℚ) :=
  ∑ x, ∑ y, (∏ j, A (x j) (o j) (y j)) * L x * R y

variable (D : Cells (Fin (J*m) → H) (Fin (J*m) → E) (Fin (J*m) → U) C)
  (P : Shifts (Fin (J*m) → H) (Fin (J*m) → E) (Fin (J*m) → U) C)
  (A : Kernel C F (·+·))

theorem single_frequency (hb : b ≤ J) (i : Shape J (J*m))
    (hi : coeff (b*(J*m)) i ≠ 0)
    (p : Pt (Fin (J*m) → H) (Fin (J*m) → E) (Fin (J*m) → U)) (η : F) :
    multiply (coeffs R g) (readAt R g hb i hi p)
      (D.xform P A η ∘ (arrange i).symm) (D.yform P A η ∘ (arrange i).symm) =
    D.bilinear P A
      (fun q => if (R.blocks (J*m)).names.key g i q = (R.blocks (J*m)).names.key g i p
        then 1 else 0) η := by
  symm
  refine Fintype.sum_equiv (arrange i) _ _ fun x => ?_
  refine Fintype.sum_equiv (arrange i) _ _ fun y => ?_
  simp only [joint,Function.comp_apply,Equiv.symm_apply_apply]

theorem recover_box (hb : b ≤ J) (i : Shape J (J*m))
    (hi : coeff (b*(J*m)) i ≠ 0)
    (p : Pt (Fin (J*m) → H) (Fin (J*m) → E) (Fin (J*m) → U)) (t : C) :
    let N := (R.blocks (J*m)).names
    (N.box g i (D.vector P t) (N.key g i p) : ℚ) =
      ∑ η, multiply (coeffs R g) (readAt R g hb i hi p)
        (D.xform P A η ∘ (arrange i).symm) (D.yform P A η ∘ (arrange i).symm) * A.out t η := by
  intro N
  rw [D.box_frequency P A]
  refine sum_congr rfl fun η _ => ?_
  rw [single_frequency]
  apply congrArg (fun f => D.bilinear P A f η * A.out t η)
  funext q
  dsimp only [N]
  by_cases eq : (R.blocks (J*m)).names.key g i q = (R.blocks (J*m)).names.key g i p <;> simp [eq]

end BOne.Round

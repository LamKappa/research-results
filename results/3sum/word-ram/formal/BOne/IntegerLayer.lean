import BOne.Regroup
import BOne.Integral

/-! Single-layer equality with the actual prefix contraction and
integer scales. This statement spans arbitrary, nonseparable signed
operands and any number of complete rank batches. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Layer
open Word3 Word3.Transform Finset Round Shell BOne.Flag

variable {H E U C V K O W F : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  [AddCommGroup C] [Field K] [AddCommGroup V] [Module K V]
  [Fintype H] [Fintype E] [Fintype U] [Fintype F] [DecidableEq C]
  {k r J b a c : ℕ}

abbrev X (H E U : Type) (J : ℕ) := Fin J → Ax H E U
abbrev Axis (H E U : Type) (J s : ℕ) := Long H E U (J*s)
abbrev Matrix (H E U O V : Type) (J b k r : ℕ) :=
  Prefix.Matrix (X H E U J) (Letters O V J b) (X H E U J) k r
abbrev Inputs (H E U C : Type) (s : ℕ) :=
  Cells (Fin s → H) (Fin s → E) (Fin s → U) (Fin s → C)
abbrev Shift (H E U C : Type) [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup U] [AddCommGroup C] (s : ℕ) :=
  Shifts (Fin s → H) (Fin s → E) (Fin s → U) (Fin s → C)
abbrev Points (H E U : Type) (s : ℕ) :=
  Pt (Fin s → H) (Fin s → E) (Fin s → U)

variable (R : Encoding (Pt H E U) W O (Grid V J)) (g : Change K V J)
  {A : Kernel C F (·+·)} (L : Integral A) (S : Matrix H E U O V J b k r)
  (hb : b ≤ J)
  (D : Inputs H E U C (J*((a+c)*k))) (P : Shift H E U C (J*((a+c)*k)))
  (i : Shape J (J*((a+c)*k))) (hi : coeff (b*(J*((a+c)*k))) i ≠ 0)
  (z : Points H E U (J*((a+c)*k))) (t : Fin (J*((a+c)*k)) → C)

def answer (a c : ℕ)
    (D : Inputs H E U C (J*((a+c)*k))) (P : Shift H E U C (J*((a+c)*k)))
    (i : Shape J (J*((a+c)*k))) (hi : coeff (b*(J*((a+c)*k))) i ≠ 0)
    (z : Points H E U (J*((a+c)*k))) (t : Fin (J*((a+c)*k)) → C) : ℤ :=
  ∑ η, Prefix.runSum S a c (L.left D P η ∘ (arrange i).symm)
    (L.right D P η ∘ (arrange i).symm) (readAt R g hb i hi z) * L.dec t η

def denominator (S : Matrix H E U O V J b k r) (L : Integral A) (n : ℕ) :=
  S.scale ^ n * L.scale (J*(n*k))

theorem scaled (hs : S.Valid (Table.lift (coeffs R g))) :
    answer R g L S hb a c D P i hi z t =
      (denominator S L (a+c):ℤ) *
      (R.blocks (J*((a+c)*k))).names.box g i (D.vector P t)
        ((R.blocks (J*((a+c)*k))).names.key g i z) := by
  let s := J*((a+c)*k)
  let Q := A.power (Fin s)
  apply (Int.cast_injective (α:=ℚ))
  rw [Int.cast_mul, recover_box R g D P Q hb i hi z t, answer, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun η _ => ?_
  have left (x : Fin ((a+c)*k) → X H E U J) :
      ((L.left D P η ∘ (arrange i).symm) x : ℚ) =
        (L.u:ℚ)^s * (D.xform P Q η ∘ (arrange i).symm) x :=
    L.left_eq D P η _
  have right (x : Fin ((a+c)*k) → X H E U J) :
      ((L.right D P η ∘ (arrange i).symm) x : ℚ) =
        (L.u:ℚ)^s * (D.yform P Q η ∘ (arrange i).symm) x :=
    L.right_eq D P η _
  rw [Int.cast_mul,Prefix.scaled S hs _ left right,L.dec_eq]
  rw [Int.cast_natCast]
  simp only [denominator,Integral.scale,Nat.cast_mul,Nat.cast_pow,s,Q]
  ring

omit [Fintype H] [Fintype E] [Fintype U] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup V] in
theorem denominator_pos (n : ℕ) : 0 < denominator S L n :=
  Nat.mul_pos (Nat.pow_pos S.pos) (L.scale_pos _)

theorem read_box (hs : S.Valid (Table.lift (coeffs R g))) :
    answer R g L S hb a c D P i hi z t / (denominator S L (a+c):ℤ) =
      (R.blocks (J*((a+c)*k))).names.box g i (D.vector P t)
        ((R.blocks (J*((a+c)*k))).names.key g i z) := by
  rw [scaled R g L S hb D P i hi z t hs]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (denominator_pos L S _).ne')

end BOne.Layer

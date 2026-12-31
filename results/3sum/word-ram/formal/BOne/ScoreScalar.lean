import BOne.ScoreMap
import BOne.Integral

/-! Integer input and output arrays of the front trial. The fact that
the active-shift test can couple all letters does not enter the transform
matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Score
open Finset Word3.Transform BOne.Screen
variable {T I G H E U C F : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E] [Fintype H] [Fintype U]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  [DecidableEq E] [DecidableEq U] [Fintype F]
  {L : Layout T I G} {s : ℕ} (B : Block L H E U)
  {K : Kernel (E × U) F (·+·)} (S : Integral K)
  (D : Input H E U C s) (P : Paint H E U C s)
  (π : (Fin s → U) →+ (Fin s → U))

def intFeed (A : Finset (Fin s → G)) (v : Fin s → Column L) : ℤ :=
  if (fun i => (v i).1) ∈ A ∧ leftTest B D P π (L.blankRow fun i => (v i).2) then 1 else 0

omit [Fintype T] [Fintype E] [Fintype H] [Fintype U] [DecidableEq E] [DecidableEq U] in
theorem feed_eq (A : Finset (Fin s → G)) (v : Fin s → Column L) :
    (intFeed B D P π A v : ℚ) = feed B D P π A v := by simp [intFeed,feed]

def intLeft (x : Fin s → H) (w : Fin s → F) :=
  ∑ z : (Fin s → E) × (Fin s → U),
    if π (D.a P (x,z.1)) = π z.2 then S.enc w (zip E U s z) else 0

def intRight (y : Fin s → H) (w : Fin s → F) :=
  ∑ j, S.enc w (zip E U s (right D P π y j))

def intScalar (u : Fin s → Row H F) :=
  intLeft S D P π (fun i => (u i).1.1) (fun i => (u i).2) *
  intRight S D P π (fun i => (u i).1.2) (fun i => (u i).2)

omit [Fintype H] in
theorem eval_left (x : Fin s → H) (w : Fin s → F) :
    (intLeft S D P π x w : ℚ) = (S.u:ℚ)^s * evalLeft D P π (tensor K s) x w := by
  rw [intLeft,Int.cast_sum,evalLeft,Word3.Contraction.forward,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold left
  split
  · rw [one_mul,S.enc_eq];rfl
  · simp

omit [Fintype H] [Fintype U] in
theorem eval_right (y : Fin s → H) (w : Fin s → F) :
    (intRight S D P π y w : ℚ) = (S.u:ℚ)^s * evalRight D P π (tensor K s) y w := by
  rw [intRight,Int.cast_sum,evalRight,mul_sum]
  exact sum_congr rfl fun j _ => S.enc_eq _ _

omit [Fintype H] in
theorem scalar_eq (u : Fin s → Row H F) :
    (intScalar S D P π u:ℚ) = ((S.u^s*S.u^s:ℕ):ℚ) * scalar K D P π u := by
  rw [intScalar,Int.cast_mul,eval_left,eval_right,scalar,Nat.cast_mul,Nat.cast_pow]
  ring

end BOne.Score

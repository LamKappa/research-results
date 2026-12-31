import BOne.ScoreScalar
import BOne.DotRun

/-! Integer forward transforms for the two factors of a trial dot
product. Every left completion is represented, while the right
factor has one compact site for each position. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Score
open Word3 Word3.Transform Word3.Stream BOne.Screen Finset
variable {H E U C F : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
    [DecidableEq E] [DecidableEq U] [Fintype F]
    {s : ℕ} {K : Kernel (E × U) F (·+·)} (S : Integral K)
    (D : Input H E U C s) (P : Paint H E U C s)
    (π : (Fin s → U) →+ (Fin s → U))

def fromLeft (x : Fin s → H) (z : Fin s → E × U) : ℤ :=
  if π (D.a P (x,fun i => (z i).1)) = π (fun i => (z i).2) then 1 else 0

def fromRight (x : Fin s → H) (z : Fin s → E × U) : ℤ :=
  if π (D.b P (x,fun i => (z i).1)) = (fun i => (z i).2) then 1 else 0

variable [Fintype E] [Fintype U]

theorem on_left (x : Fin s → H) (w : Fin s → F) :
    axisSum S.fromData (fromLeft D P π x) w = intLeft S D P π x w := by
  rw [axisSum,←Equiv.sum_comp (zip E U s),intLeft]
  refine sum_congr rfl fun j _ => ?_
  simp only [fromLeft,ite_mul,one_mul,zero_mul]
  rfl

theorem on_right (x : Fin s → H) (w : Fin s → F) :
    axisSum S.fromData (fromRight D P π x) w = intRight S D P π x w := by
  rw [axisSum,←Equiv.sum_comp (zip E U s),Fintype.sum_prod_type,intRight]
  refine sum_congr rfl fun j _ => ?_
  let m := π (D.b P (x,j))
  rw [sum_eq_single m]
  · change (if m=m then (1:ℤ) else 0)*_ = _
    rw [ite_eq_left rfl,one_mul]
    rfl
  · intro k _ hk
    change (if m=k then (1:ℤ) else 0)*_ = 0
    rw [ite_eq_right (Ne.symm hk),zero_mul]
  · simp

end BOne.Score

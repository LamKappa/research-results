import BOne.ScatterGuard

/-! Insert each entry of an accessible result vector into the
common accumulator at its own address. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

theorem insert_vector (n : NatFast C M) (r : Fill.Local C M f) :
    Adds C (fun _ => 0) M f := by
  have jobs : Deposit.Jobs C (fun _ => 0) (N:=M) (M:=M)
      (fun _ _ => 1) (fun x i => delta i (f x i)) := by
    intro Y E π e j hj
    exact single_update (j:=j) hj (r e j hj)
  have cmd := jobs.sum n
  refine (cmd.factor (L:=M) 2 ?_).replace ?_
  · intro x;simp [Deposit.feeSum,Nat.mul_comm]
  · intro x i;simp [total,delta]

end BOne.Arrays

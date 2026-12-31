import BOne.FirstTest

/-! The whole signed shift table is a paid compact grid.
Smallness of the tensor factors absorbs the extra shape scan. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
open BOne.Screen BOne.Flag
variable {J b : ℕ} (T : Certificate p m J b)
    {t : X → ℕ}

include T in
theorem gain_cost (n : ℕ) :
    ambient p m J n*((J+1)^n+1) ≤ 2*level p m n^timeBits := by
  have f : J+1 ≤ 2^Seven.length p m := by
    have := T.slack.flag
    omega
  have z : 0 < level p m n := Nat.pow_pos (by decide : 0 < 2)
  have l : (J+1)^n ≤ level p m n :=
    (Nat.pow_le_pow_left f _).trans_eq (pow_mul ..).symm
  have a := Nat.mul_le_mul (ambient_bound T n)
    (show (J+1)^n+1 ≤ 2*level p m n by omega)
  rw [Nat.mul_left_comm,←pow_succ] at a
  exact a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right z (by decide : shiftBits+1+1 ≤ timeBits)))

theorem gains (w : Width B s) (large : ∀ x, 100 ≤ level p m (s x)) :
    Made B (Fintype.equivFin (GAlphabet p m J)) s (testSpace p m s) (testCost p m s)
      (fun x => Names.gain T.g (b*s x)) := by
  refine (Shell.gains T.g b w).enlarge ?_ ?_
  · intro x
    exact (ambient_bound T _).trans (Nat.pow_le_pow_right
      (Nat.pow_pos (by decide : 0 < 2)) (by decide : shiftBits+1 ≤ memBits+1))
  · intro x
    exact (gain_cost T _).trans ((Nat.mul_le_mul_right _
      (le_trans (by decide : 2 ≤ 100) (large x))).trans_eq (pow_succ' ..).symm)

end BOne.Emitter

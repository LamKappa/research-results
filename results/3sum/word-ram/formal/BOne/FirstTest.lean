import BOne.ReverseBasis

/-! Both the reverse-code cardinality and the front Y score are
ordinary one-word results over the full variable-dimensional grid. -/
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
theorem small_ambient (n : ℕ) :
    ambient p m J n + 1 ≤ 2*level p m n^timeBits := by
  have z : 0 < level p m n := Nat.pow_pos (by decide : 0 < 2)
  have h : ambient p m J n ≤ level p m n^timeBits :=
    (ambient_bound T n).trans (Nat.pow_le_pow_right z (by decide : shiftBits+1 ≤ timeBits))
  have t : 0 < level p m n ^ timeBits := Nat.pow_pos z
  omega

theorem reversal (w : Width B s)
    (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (large : ∀ x, 100 ≤ level p m (s x)) :
    Scalar B (testSpace p m s) (testCost p m s) (fun x => (basis T (s x):ℤ)) := by
  refine (basis_run T w gain).enlarge ?_ ?_
  · exact fun x => Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
  · intro x
    exact (small_ambient T _).trans ((Nat.mul_le_mul_right _
      (le_trans (by decide : 2 ≤ 100) (large x))).trans_eq (pow_succ' ..).symm)

theorem kept_by_views {r : (x : X) → Scheme p m (s x)}
    (h : Readable B p m s D) (k : FrontMap B p m s (fun x => paintFront (r x)))
    (w : NatFast B t) (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (large : ∀ x, 100 ≤ level p m (s x)) :
    Scalar B (testSpace p m s) (testCost p m s)
      (fun x => (scoreY T (D x) (r x) (t x):ℤ)) := by
  refine (observed T h k w gain).enlarge ?_ (fun x => visits_bound T s x (large x))
  intro x
  exact (le_trans (by decide : 3 ≤ 100) (large x)).trans
    (Nat.le_self_pow (Nat.succ_ne_zero _) _)

end BOne.Emitter

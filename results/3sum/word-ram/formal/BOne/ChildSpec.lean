import BOne.UniformCeiling
import BOne.TapeReplace

/-! A fixed, deterministic child program, shared by every masked
and unmasked call. The specification output is the store of its
proved execution; the caller can read it only after running the code. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}

structure Child (κ w : ℕ) where
  code : Code
  d : ℕ
  cost : ℕ
  pos : 0 < cost
  checked : Dispatch.Checked code (κ+3) w d cost
  size : ℕ → ℕ
  time : ℕ → ℕ
  size_eq : ∀ n, size n = cost * Budget.size n ^ Budget.space
  time_eq : ∀ n, time n = cost * Budget.size n ^ Budget.time

theorem children (h : StrongThree) (κ w : ℕ) : Nonempty (Child κ w) := by
  obtain ⟨c,d,u,_,hu,q⟩ := h (κ+3) w (by omega)
  exact ⟨⟨c,d,u,hu,q,(fun n => u * Budget.size n ^ Budget.space),
    (fun n => u * Budget.size n ^ Budget.time),fun _ => rfl,fun _ => rfl⟩⟩

namespace Child
open scoped Classical
variable (A : Child κ w) {n : ℕ} {x : Instance}

def result (n : ℕ) (x : Instance) : Store :=
  if h : Admissible x (n+2) (κ+3) w then (A.checked _ _ h).choose else Word3.zero

def gate (n : ℕ) := 9 + inputWords (n+2)
def arena (n : ℕ) := gate n + A.size n

theorem run (h : Admissible x (n+2) (κ+3) w) :
    ∃ s t, Completion A.code (n+2) A.d x (A.result n x) s t ∧ x.Rows (A.result n x) ∧
      s ≤ A.size n ∧ t ≤ A.time n := by
  rw [result,dite_eq_left h,A.size_eq,A.time_eq]
  obtain ⟨s,t,r,u,_,_,ht,hs⟩ := (A.checked _ _ h).choose_spec
  refine ⟨s,t,r,u,Budget.dominate hs,?_⟩
  exact (show t ≤ Word3.total (n+2) s t from Nat.le_add_right ..).trans (Budget.dominate ht)

theorem rows (h : Admissible x (n+2) (κ+3) w) : x.Rows (A.result n x) := by
  obtain ⟨_,_,_,u,_⟩ := A.run h
  exact u

theorem span (h : Admissible x (n+2) (κ+3) w) : 4*x.c ≤ A.size n := by
  obtain ⟨_,_,r,_,l,_⟩ := A.run h
  exact r.allocated.trans l

theorem fits (h : Admissible x (n+2) (κ+3) w) :
    Ram.Fits (limit (n+2) A.d) (A.result n x) := by
  obtain ⟨_,_,r,_⟩ := A.run h
  exact r.executed.safe fun _ => Nat.zero_le _

theorem lower (n : ℕ) : n+4 ≤ A.size n := by
  rw [A.size_eq]
  exact (Budget.padded (by decide : Budget.unit ≤ Budget.space)).trans
    (Nat.le_mul_of_pos_left _ A.pos)

theorem bigger (n : ℕ) : A.size n ≤ A.time n := by
  rw [A.size_eq,A.time_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (Budget.two n))
    (by decide : Budget.space ≤ Budget.time))

theorem clock (n : ℕ) : A.arena n ≤ 10*A.time n := by
  have z := (A.lower n).trans (A.bigger n)
  have h := A.bigger n
  unfold arena gate inputWords
  omega

end Child
end BOne.Single

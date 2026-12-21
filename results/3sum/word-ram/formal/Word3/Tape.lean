import Word3.Loop
import Word3.Contract
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-! Access to original positions, including padding and signed weights.
The algorithm never receives sorted or pre-aggregated records. -/
namespace Word3
open Ram
def device (x : Instance) (n s w : ℕ) : Device :=
  ⟨x.tape n,inputWords n,s,w⟩

variable {κ h n : ℕ} {x : Instance}

namespace Admissible

theorem tapeA (hx : Admissible x n κ h) (i : Fin x.a) :
    x.tape n (i.val+4) = x.A i := by
  have ha := hx.lengthA
  simp [Instance.tape, show i.val < n by omega,Instance.pad,i.isLt]

theorem tapef (hx : Admissible x n κ h) (i : Fin x.a) :
    x.tape n ((n+i.val)+4) = x.f i := by
  have ha := hx.lengthA
  simp [Instance.tape,show ¬n+i.val < n by omega,show n+i.val < 2*n by omega,Instance.pad,i.isLt]

theorem tapeB (hx : Admissible x n κ h) (j : Fin x.b) :
    x.tape n ((2*n+j.val)+4) = x.B j := by
  have ha := hx.lengthB
  simp [Instance.tape,show ¬2*n+j.val < n by omega,show ¬2*n+j.val < 2*n by omega,
    show 2*n+j.val < 3*n by omega,Instance.pad,j.isLt]

theorem tapeg (hx : Admissible x n κ h) (j : Fin x.b) :
    x.tape n ((3*n+j.val)+4) = x.g j := by
  have ha := hx.lengthB
  simp [Instance.tape,show ¬3*n+j.val < n by omega,show ¬3*n+j.val < 2*n by omega,
    show ¬3*n+j.val < 3*n by omega,show 3*n+j.val < 4*n by omega,Instance.pad,j.isLt]

theorem tapeC (_hx : Admissible x n κ h) (k : Fin x.c) :
    x.tape n ((4*n+k.val)+4) = x.C k := by
  simp [Instance.tape,show ¬4*n+k.val < n by omega,show ¬4*n+k.val < 2*n by omega,
    show ¬4*n+k.val < 3*n by omega,show ¬4*n+k.val < 4*n by omega,Instance.pad,k.isLt]

theorem tape_short (hx : Admissible x n κ h) {w : ℕ} (hv : n^κ ≤ w)
    (hf : (n+2)^h ≤ w) (hn : n ≤ w) : Fits w (x.tape n) := by
  have p {l : ℕ} (a : Fin l → ℤ) (b : ℕ) (bound : ∀ i, (a i).natAbs ≤ b)
      (lt : b ≤ w) (i : ℕ) : (Instance.pad a i).natAbs ≤ w := by
    unfold Instance.pad
    split
    · exact (bound _).trans lt
    · exact Nat.zero_le _
  intro i
  match i with
  | 0 => exact Int.natAbs_natCast _ ▸ hn
  | 1 => simpa [Instance.tape] using hx.lengthA.trans hn
  | 2 => simpa [Instance.tape] using hx.lengthB.trans hn
  | 3 => simpa [Instance.tape] using hx.lengthC.trans hn
  | a+4 =>
    rw [Instance.tape]
    split_ifs
    · exact p _ _ hx.valuesA hv _
    · exact p _ _ hx.weightsA hf _
    · exact p _ _ hx.valuesB hv _
    · exact p _ _ hx.weightsB hf _
    · exact p _ _ hx.valuesC hv _

end Admissible
end Word3

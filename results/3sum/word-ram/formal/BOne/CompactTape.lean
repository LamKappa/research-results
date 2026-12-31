import BOne.AssembleSingle
import Word3.Tape

/-! Two source layouts. The compact option contains two lengths,
the single value array and the two weight arrays. Its padding
outside the actual length is zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}

def compact (n : ℕ) (a : Single) : Store
  | 0 => n
  | 1 => a.len
  | i+2 => if i < n then Instance.pad a.val i
      else if i < 2*n then Instance.pad a.f (i-n) else Instance.pad a.g (i-2*n)

def sourceLine (short : Bool) (n : ℕ) (a : Single) :=
  if short then compact n a else a.input.tape n

def sourceSize (short : Bool) (n : ℕ) :=
  if short then 2+3*n else inputWords n

def aSlot (short : Bool) (_ i : ℕ) := if short then i+2 else i+4
def fSlot (short : Bool) (n i : ℕ) := if short then n+i+2 else n+i+4
def gSlot (short : Bool) (n i : ℕ) := if short then 2*n+i+2 else 3*n+i+4

variable {a : Single} {n : ℕ} (short : Bool)
    (h : Admissible a.input n κ w)
include h

theorem raw_val (i : a.Pos) :
    aSlot short n i.val < sourceSize short n ∧ sourceLine short n a (aSlot short n i.val) = a.val i := by
  have u : a.len ≤ n := h.lengthA
  have v : i.val < n := i.isLt.trans_le u
  cases short
  · exact ⟨by simp [aSlot,sourceSize,inputWords];omega,h.tapeA i⟩
  · exact ⟨by simp [aSlot,sourceSize];omega,by simp [sourceLine,compact,aSlot,v,Instance.pad,i.isLt]⟩

theorem raw_f (i : a.Pos) :
    fSlot short n i.val < sourceSize short n ∧ sourceLine short n a (fSlot short n i.val) = a.f i := by
  have u : a.len ≤ n := h.lengthA
  have v : i.val < n := i.isLt.trans_le u
  cases short
  · exact ⟨by simp [fSlot,sourceSize,inputWords];omega,h.tapef i⟩
  · exact ⟨by simp [fSlot,sourceSize];omega,by
      simp [sourceLine,compact,fSlot,show n+i.val < 2*n by omega,Instance.pad,i.isLt]⟩

theorem raw_g (i : a.Pos) :
    gSlot short n i.val < sourceSize short n ∧ sourceLine short n a (gSlot short n i.val) = a.g i := by
  have u : a.len ≤ n := h.lengthA
  have v : i.val < n := i.isLt.trans_le u
  cases short
  · exact ⟨by simp [gSlot,sourceSize,inputWords];omega,h.tapeg i⟩
  · exact ⟨by simp [gSlot,sourceSize];omega,by
      simp [sourceLine,compact,gSlot,show ¬2*n+i.val < n by omega,Instance.pad,i.isLt]⟩

theorem source_limit {u : ℕ} (hv : n^κ ≤ u) (hw : (n+2)^w ≤ u) (hn : n ≤ u) :
    Ram.Fits u (sourceLine short n a) := by
  cases short
  · exact h.tape_short hv hw hn
  intro i
  have l : a.len ≤ n := h.lengthA
  have pad {f : a.Pos → ℤ} (g : ∀ i, (f i).natAbs ≤ u) (i : ℕ) :
      (Instance.pad f i).natAbs ≤ u := by unfold Instance.pad;split;exact g _;exact Nat.zero_le _
  match i with
  | 0 => simpa [sourceLine,compact] using hn
  | 1 => simpa [sourceLine,compact] using l.trans hn
  | j+2 =>
    simp only [sourceLine,ite_true,compact]
    split
    · exact pad (f:=a.val) (fun i => (h.valuesA i).trans hv) _
    split
    · exact pad (f:=a.f) (fun i => (h.weightsA i).trans hw) _
    exact pad (f:=a.g) (fun i => (h.weightsB i).trans hw) _

end BOne.Single

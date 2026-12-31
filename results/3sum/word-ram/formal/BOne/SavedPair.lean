import BOne.MaskReadJob
import BOne.ChildPaid

/-! A two-word accumulator per original target. The value at a
pass boundary is exactly the suffix of the predetermined job list. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}

namespace Child
variable (A : Child κ w)

def masked (n : ℕ) (x : Single) (j : Job n) := A.result n (x.paint j)
def snapshot (n : ℕ) (x : Single) (i : ℕ) :=
  x.loop (A.masked n x) ((jobs n).drop i)

def lane (c : ℤ × ℤ) (i : Fin 2) := if i.val=0 then c.1 else c.2

def pairsOf (n : ℕ) (x : Single) (i : ℕ) (z : Fin (x.len*2)) :=
  lane (A.snapshot n x i (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2

def turned (x : Single) (z : Fin (x.len*2)) :=
  let i := (finProdFinEquiv.symm z).1
  let k := (finProdFinEquiv.symm z).2
  4*i.val + 2 + k.val

variable {n : ℕ} (x : Single)

theorem init (i : Fin (x.len*2)) : A.pairsOf n x (qty n) i = 0 := by
  unfold pairsOf snapshot
  rw [List.drop_eq_nil_of_le (qty_eq n).le]
  simp [loop,lane]

theorem step (r : Fin (qty n)) (z : Fin (x.len*2)) :
    let i := (finProdFinEquiv.symm z).1
    A.pairsOf n x r.val z =
      if usable (jobAt r) i ∧ A.masked n x (jobAt r) (4*i.val) ≠ 0 then
        A.masked n x (jobAt r) (turned x z)
      else A.pairsOf n x (r.val+1) z := by
  intro i
  have e : A.snapshot n x r.val =
      x.next (A.snapshot n x (r.val+1)) (jobAt r) (A.masked n x (jobAt r)) := by
    simp only [snapshot,tail_cons r,loop,List.reverse_cons,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
  unfold pairsOf
  rw [e,next]
  split
  · let l : Fin 2 := (finProdFinEquiv.symm z).2
    unfold lane turned
    by_cases h : l.val=0
    · dsimp only
      rw [ite_eq_left h,h,Nat.add_zero]
    · have k : l.val=1 := by omega
      dsimp only
      rw [ite_eq_right h,k]
  · rfl

theorem small_pair (h : Admissible x.input n κ w) (z : Fin (x.len*2)) (i : ℕ) :
    (A.pairsOf n x i z).natAbs ≤ limit (n+2) A.d := by
  unfold pairsOf snapshot
  generalize (jobs n).drop i = l
  induction l with
  | nil => simp [loop,lane]
  | cons r l ih =>
    have e : x.loop (A.masked n x) (r::l) = x.next (x.loop (A.masked n x) l) r (A.masked n x r) :=
      by simp [loop]
    rw [e,next]
    split
    · unfold lane
      split <;> exact A.fits (x.admissible h r) _
    exact ih

end Child
end BOne.Single

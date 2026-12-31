import BOne.GroupRead
import BOne.PlusVector

/-! Read the exact four fields of a single-list output. The
witness pair is independent of the sign and total of the weights. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n : X → ℕ} {a : X → Single} 
namespace Child
variable (A : Child κ w)

def answer (n : ℕ) (a : Single) := a.single n (A.result n)
def answerVec (n : X → ℕ) (a : X → Single) (x : X) (i : Fin (four a x)) :=
  A.answer (n x) (a x) i.val
def plain (n : X → ℕ) (a : X → Single) (x : X) := A.fields (n x) (a x).input

theorem answers {n : ℕ} {x : Single} (h : Admissible x.input n κ w) :
    x.answers (A.answer n x) :=
  x.with_fixed h (A.result n) fun _ u => A.rows u

theorem read_pair (f : Fill.Local C (pairSize a) (A.pairs n a))
    {k : (x : X) → (a x).Pos} (hk : NatFast C (fun x => (k x).val)) (j : Fin 2) :
    Ram.Fast C (fun x => lane ((a x).loop (A.masked (n x) (a x)) (jobs (n x)) (k x)) j) := by
  have u := f C.self (fun x => finProdFinEquiv (k x,j))
    ((NatFast.const C j.val).add ((NatFast.const C 2).mul hk))
  exact u.change fun _ => by simp only [pairs,pairsOf,snapshot,Equiv.symm_apply_apply,List.drop_zero,id_eq]

theorem read_plain (f : Fill.Local C (four a) (A.plain n a))
    {k : (x : X) → (a x).Pos} (hk : NatFast C (fun x => (k x).val))
    (j : ℕ) (hj : j < 4) :
    Ram.Fast C (fun x => A.result (n x) (a x).input (4*(k x).val+j)) :=
  f C.self (fun x => ⟨4*(k x).val+j,by have u : (k x).val < (a x).len := (k x).isLt;simp only [four,id_eq];omega⟩)
    (((NatFast.const C 4).mul hk).add (.const C j))

theorem read_result (h : Single.Source C n a κ w)
    (u : Fill.Local C (four a) (A.plain n a)) (f : Fill.Local C (pairSize a) (A.pairs n a))
    (r : Dict.Lookup C (fun x => Corrections.lookup (a x)))
    (i : (x : X) → Fin (four a x)) (hi : NatFast C (fun x => (i x).val)) :
    Ram.Fast C (fun x => A.answerVec n a x (i x)) := by
  let k := fun x => (⟨(i x).val/4,by have t := (i x).isLt;unfold four at t;omega⟩ : (a x).Pos)
  have pos : NatFast C (fun x => (k x).val) := hi.div (.const C 4)
  have idx := hi.mod (.const C 4) fun _ => by decide
  have eq (b : ℕ) : Tests C (fun x => (i x).val%4=b) := idx.eq (.const _ b)
  have v := Corrections.counts (i:=k) h r pos (A.read_plain u (k:=k) pos 0 (by decide))
  have g := Corrections.sums (i:=k) h r pos (A.read_plain u (k:=k) pos 1 (by decide))
  have l := A.read_pair f (k:=k) pos 0
  have b := A.read_pair f (k:=k) pos 1
  refine (Ram.Fast.ite (eq 0) v (Ram.Fast.ite (eq 1) g (Ram.Fast.ite (eq 2) l b))).change ?_
  intro x
  have ok : (i x).val/4 < (a x).input.c := (k x).isLt
  dsimp only [answerVec,answer,single,combine,AnswerVector.serialize]
  rw [dite_eq_left ok]
  rfl

end Child
end BOne.Single

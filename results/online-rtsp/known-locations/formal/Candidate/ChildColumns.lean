import Candidate.SumDigits
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def plusHalf := (feature (.mass 3)).times (3/2)
def minusHalf (i : Index) := (feature (.remain i)).minus plusHalf
def childCash (i : Index) : Cash := ⟨unitAt i (3/2),zeroP,zeroP⟩

theorem old_only (f : Fee) (i : Index) :
    (f.plus ((feature (.old i)).times (3/2))).line=f.line := by
  simp only [Fee.plus,Fee.times,feature,zeroRow,zeroP,Rat.mul_zero,Rat.add_zero]

theorem child_lines (a b : Row) (i : Index) :
    (childPair i a b).line=((normalized a plusHalf).plus (normalized b (minusHalf i))).line :=
  old_only _ _

theorem cash_zero (e : Fee) (q : e.price=zeroCash) (a : Row) :
    (normalized a e).price=zeroCash := by
  simp only [normalized,Fee.plus,Fee.minus,Fee.times,feature,q,zeroCash,zeroP,
    Rat.mul_zero,Rat.add_zero]
  rfl

theorem child_coins (i : Index) (a b : Row) : (childPair i a b).price=childCash i := by
  have k0 : plusHalf.price=zeroCash := by
    simp only [plusHalf,Fee.times,feature,zeroCash,zeroP,Rat.mul_zero];rfl
  have k1 : (minusHalf i).price=zeroCash := by
    simp only [minusHalf,Fee.minus,Fee.plus,Fee.times,feature,k0,zeroCash,zeroP,Rat.mul_zero,
      Rat.add_zero];rfl
  have q (e f : Fee) (e0 : e.price=zeroCash) (f0 : f.price=zeroCash) :
      ((e.plus f).plus ((feature (.old i)).times (3/2))).price=childCash i := by
    simp only [Fee.plus,Fee.times,e0,f0,feature,zeroCash,zeroP,childCash,Rat.mul_zero,
      Rat.zero_add,single_mul]
    rfl
  exact q _ _ (cash_zero _ k0 a) (cash_zero _ k1 b)

theorem not_blank (i : Index) : childForms i≠[] := by
  intro e
  exact Bool.false_ne_true (congrArg List.isEmpty e)

structure ChildBlock (i : Index) (left right : Sheet) (charge : Nat) : Prop where
  first : Sealed ordinary (fun a => (normalized a plusHalf).line) left
  second : Sealed ordinary (fun a => (normalized a (minusHalf i)).line) right
  cash : money (childCash i) charge=true

def bothHalf (p q t : Sheet) (u v x : Nat) :=
  p.tests q u && p.tests t v && jointFees p.size u v x

end OnlineRTSP.Deterministic.Columns


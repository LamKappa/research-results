import Candidate.LinearColumns
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def reserveAt (i : Index) (q : Rat) : Point := fun k => q*unitAt i 1 k

def ticketsLeft (i j : Index) (q : Rat) (a : Row) : Point := fun k =>
  (-1)*((a.intercept+a.slope)*reserveAt i q k)+(-1)*(a.discount*
    (unitAt j 1 k+(-1)*(if i=j then reserveAt i q k else 0)))

def headBody (i j : Index) (q : Rat) (a : Row) : Record16 :=
  ⟨0,0,1+a.intercept,a.slope-1,-1,0,0,ticketsLeft i j q a,0,zeroP⟩

theorem linear_explicit (i j : Index) (q : Rat) (a : Row) :
    linearHead i j q a=⟨headBody i j q a,zeroCash⟩ := by
  unfold headBody ticketsLeft reserveAt
  by_cases z : i=j <;>
    simp only [linearHead,z,ite_true,ite_false,zeroFee,
      feature,Fee.minus,Fee.plus,Fee.times,zeroRow,zeroCash,zeroP,
      Rat.add_zero,Rat.zero_add,Rat.mul_one,Rat.mul_zero] <;> rfl

def shiftLine (b : Bool) : Record16 :=
  if b then
    ⟨1/alpha*((-1)*(1+alpha)),1/alpha*((-1)*alpha),0,0,1/alpha,0,1,zeroP,
      1/alpha*(-1)+(-1),zeroP⟩
  else {zeroRow with sigma:=1}

theorem shifted_line (b : Bool) :
    (if b then geomLine else feature .sigma)=⟨shiftLine b,zeroCash⟩ := by
  cases b
  · rfl
  · simp only [geomLine,shiftLine,ite_true,feature,Fee.minus,Fee.plus,Fee.times,
      zeroRow,zeroCash,zeroP,Rat.add_zero,Rat.zero_add,Rat.mul_one,Rat.mul_zero]
    rfl

def headCash (i : Index) (q : Rat) (b : Bool) : Cash :=
  if b then ⟨unitAt i q,zeroP,unitAt i (1-q)⟩ else ⟨zeroP,unitAt i 1,zeroP⟩
def feeMass (i : Index) (q : Rat) (b : Bool) : Point :=
  if b then unitAt i (3/2-q) else zeroP
def feeTime (i : Index) (q : Rat) (b : Bool) : Point :=
  if b then unitAt i (q-1) else zeroP

theorem bill_form (i : Index) (q : Rat) (b : Bool) :
    (if b then graft i q else feature (.live i))=
      ⟨{zeroRow with remain:=feeTime i q b,masses:=feeMass i q b},headCash i q b⟩ := by
  cases b
  · rfl
  · exact unit_install i q

end OnlineRTSP.Deterministic.Columns


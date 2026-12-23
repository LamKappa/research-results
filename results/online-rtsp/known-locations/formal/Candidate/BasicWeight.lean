import Candidate.LaneProofs
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
structure Tax where
  remain : Rat
  mass : Rat
  old : Rat
  held : Rat

def installedAt (f : Bool) (q : Rat) : Tax :=
  if f && decide (0<q ∧ q<1) then ⟨q-1,3/2-q,q,1-q⟩ else ⟨0,0,capRate q,0⟩

def localFee (i : Index) (w : Tax) : Fee :=
  ⟨{zeroRow with remain:=unitAt i w.remain, masses:=unitAt i w.mass},
   ⟨unitAt i w.old,zeroP,unitAt i w.held⟩⟩

def across (g : Index→Tax) : Fee :=
  ⟨{zeroRow with remain:=(fun i => (g i).remain),masses:=(fun i => (g i).mass)},
   ⟨fun i => (g i).old,zeroP,fun i => (g i).held⟩⟩

theorem single_mul (i : Index) (q : Rat) : (fun j => q*unitAt i 1 j)=unitAt i q := by
  funext j;unfold unitAt put;split <;> simp

theorem unit_none (i : Index) : unitAt i 0=zeroP := by funext j;simp [unitAt,put,zeroP]

theorem unit_time (i : Index) (q : Rat) :
    (feature (.remain i)).times q=localFee i ⟨q,0,0,0⟩ := by
  simp only [localFee,feature,Fee.times,zeroRow,zeroCash,unit_none,single_mul,zeroP,Rat.mul_zero]
  rfl

theorem unit_install (i : Index) (q : Rat) :
    graft i q=localFee i ⟨q-1,3/2-q,q,1-q⟩ := by
  simp only [graft,localFee,feature,Fee.times,Fee.plus,zeroRow,zeroCash,
    single_mul,zeroP,Rat.mul_zero,Rat.zero_add,Rat.add_zero]
  rfl

theorem unit_basic (i : Index) (q : Rat) :
    oldTrial i q=localFee i ⟨0,0,capRate q,0⟩ := by
  simp only [oldTrial,localFee,feature,Fee.times,zeroRow,zeroCash,unit_none,
    single_mul,zeroP,Rat.mul_zero]
  rfl

theorem join_at (g : Point) :
    (fun i => (unitAt 0 (g 0) i+unitAt 1 (g 1) i)+(unitAt 2 (g 2) i+unitAt 3 (g 3) i))=g := by
  funext i
  rcases choices i with rfl|rfl|rfl|rfl <;>
    simp [unitAt,put] <;> grind

theorem four_units (g : Index→Tax) :
    feeSum (fun i => localFee i (g i))=across g := by
  simp only [feeSum,localFee,Fee.plus,zeroRow,zeroP,Rat.zero_add,across,
    join_at (fun i => (g i).remain),join_at (fun i => (g i).mass),
    join_at (fun i => (g i).old),join_at (fun i => (g i).held)]
  rfl

theorem bulk_witness (q : Point) :
    bulkTime q=across (fun i => ⟨q i,0,0,0⟩) := by
  simp only [bulkTime,unit_time,four_units]

theorem bulk_tax (f : Bool) (q : Point) :
    bulkLoss f q=across (fun i => installedAt f (q i)) := by
  rw [bulkLoss,←four_units]
  apply congrArg feeSum
  funext i;rw [installedAt];split
  · exact unit_install ..
  · exact unit_basic ..

end OnlineRTSP.Deterministic.Columns


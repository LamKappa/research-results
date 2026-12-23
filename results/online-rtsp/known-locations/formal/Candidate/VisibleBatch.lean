import Candidate.FrontColumns
import Candidate.MixedTime
import Candidate.SplitPair
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def enabled (sel : Index→Bool) : Point := fun i => if sel i then 1 else 0

theorem selected_time (sel : Index→Bool) : lengthOn sel=bulkTime (enabled sel) := by
  rw [lengthOn,bulkTime];apply congrArg feeSum
  funext i
  simp only [enabled];split <;>
    simp only [Fee.times,feature,zeroFee,zeroRow,zeroCash,zeroP,Rat.zero_mul,Rat.one_mul] <;> rfl

theorem selected_run (sel : Index→Bool) :
    lengthOn sel=twoSets (enabled sel) zeroP := by
  rw [selected_time,bulk_witness];rfl

theorem flat_rate (q : Point) : bulkTime q=twoSets q zeroP := by rw [bulk_witness];rfl

def keepMatrix (sel : Index→Bool) (q : Point) (i : Index) (a : Row) : Record16 :=
  ⟨0,0,1,(-1)+a.slope,-1,-1,0,
    fun j => (a.intercept*enabled sel j+a.slope*((-1)*q j))+
       (-1)*(a.discount*unitAt i 1 j),0,zeroP⟩

def keepCash (q : Point) : Cash := ⟨(fun i => capRate (q i)),zeroP,zeroP⟩

theorem hold_form (sel : Index→Bool) (q : Point) (i : Index) (a : Row) :
    holdLine sel q i a=⟨keepMatrix sel q i a,keepCash q⟩ := by
  rw [holdLine]
  simp only [selected_run,flat_rate,bulk_tax,twoSets,Fee.plus,Fee.minus,Fee.times,feature,
    zeroRow,zeroCash,zeroP,across,installedAt,Bool.false_and,Bool.false_eq_true,ite_false,
    Rat.zero_add,Rat.add_zero,Rat.mul_zero,Rat.mul_one,keepMatrix,keepCash]
  rfl

theorem keep_prices {i : Index} {q : Point} {sel : Index→Bool} {l : List Row} {s : Sheet}
    (live : l≠[]) (chosen : Sealed l (keepMatrix sel q i) s)
    (paid : money (keepCash q) u=true) :
    Rows (l.map (holdLine sel q i)) s u :=
  simple_prices (hold_form sel q i) live chosen paid

end OnlineRTSP.Deterministic.Columns


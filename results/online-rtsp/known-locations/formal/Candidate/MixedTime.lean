import Candidate.ChildCharge
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def twoSets (q r : Point) : Fee :=
  ⟨{zeroRow with remain:=q,masses:=r},zeroCash⟩

def normalVector (q r : Point) (a : Row) : Record16 :=
  ⟨0,0,1,directionF a,directionV a,directionV a,0,
    fun i => directionQ false (q i) a,0,fun i => directionQ false (r i) a⟩

theorem normal_eval (q r : Point) (a : Row) :
    (normalized a (twoSets q r)).line=normalVector q r a := by
  simp only [normalized,feature,twoSets,Fee.times,Fee.minus,Fee.plus,zeroRow,zeroP,
    normalVector,directionF,directionV,directionQ,installedAt,Bool.false_and,
    Bool.false_eq_true,ite_false,Rat.mul_zero,Rat.zero_add,Rat.add_zero,Rat.mul_one]

theorem positive_half : plusHalf=twoSets zeroP (unitAt 3 (3/2)) := by
  simp only [plusHalf,twoSets,feature,Fee.times,zeroCash,zeroRow,zeroP,
    Rat.mul_zero,single_mul]
  rfl

theorem negative_half (i : Index) :
    minusHalf i=twoSets (unitAt i 1) (unitAt 3 (-(3/2))) := by
  have k : (fun j => (-1)*unitAt 3 (3/2) j)=unitAt 3 (-(3/2)) := by
    funext j;unfold unitAt put;split <;> grind
  simp only [minusHalf,positive_half,twoSets,feature,Fee.times,Fee.minus,Fee.plus,zeroCash,
    zeroRow,zeroP,k,Rat.mul_zero,Rat.zero_add,Rat.add_zero]
  rfl

def twoSheet (f0 v : Nat) (r k : Four Nat) : Sheet :=
  ⟨ordinary.length,[emptyBar,emptyBar,fixedBar,f0,v,v,emptyBar,r 0,r 1,r 2,r 3,emptyBar,
    k 0,k 1,k 2,k 3]⟩

theorem two_series {q r : Point} {x y : Four Nat} {f0 v : Nat}
    (first : Packed ordinary directionF f0) (next : Packed ordinary directionV v)
    (marked : ∀ i, Packed ordinary (directionQ false (q i)) (x i))
    (second : ∀ i, Packed ordinary (directionQ false (r i)) (y i)) :
    Sealed ordinary (fun a => (normalized a (twoSets q r)).line) (twoSheet f0 v x y) := by
  have e : (fun a => (normalized a (twoSets q r)).line)=normalVector q r := funext (normal_eval _ _)
  rw [e]
  have x0 : Packed ordinary (fun _ => 0) emptyBar := repeatValue (by decide +kernel)
  have x1 : Packed ordinary (fun _ => 1) fixedBar := repeatValue (by decide +kernel)
  apply Woven.finish
  refine Woven.put x0 (Woven.put x0 (Woven.put x1 (Woven.put first (Woven.put next
    (Woven.put next (Woven.put x0 ?_))))))
  refine Woven.put (marked 0) (Woven.put (marked 1)
    (Woven.put (marked 2) (Woven.put (marked 3) (Woven.put x0 ?_))))
  exact Woven.put (second 0) (Woven.put (second 1) (Woven.put (second 2) (Woven.put (second 3) Woven.start)))

end OnlineRTSP.Deterministic.Columns


import Candidate.OldBalance
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def observedAt (o : List Nat) (i : Index) (last : Bool) :=
  if last then enabled (fun j => o.contains j.val) else unitAt i 1

theorem observed_vector (o : List Nat) (i : Index) (last : Bool) :
    observedCharge o i last=⟨zeroRow,⟨zeroP,observedAt o i last,zeroP⟩⟩ := by
  cases last
  · rfl
  · let c := enabled (fun j => o.contains j.val)
    have h (j : Index) :
        (if o.contains j.val then feature (.live j) else zeroFee)=
        Fee.mk zeroRow ⟨zeroP,unitAt j (c j),zeroP⟩ := by
      simp only [enabled,c];split <;> simp only [feature,zeroFee,unit_none,zeroCash]
    have e := funext h
    rw [observedCharge,e]
    simp only [feeSum,Fee.plus,zeroRow,zeroP,Rat.zero_add,join_at c];rfl

def seenFee (o : List Nat) (i : Index) (stamp : Rat) (last : Bool) : Cash :=
  ⟨zeroP,fun k => unitAt i 1 k+(-1)*(stamp*observedAt o i last k),zeroP⟩

def seenRegister (i : Index) (q stamp : Rat) (a : Row) : Record16 :=
  let d := denominator i i a*capRate q
  let u := 1/d
  let risk := max 0 (stamp-(1-a.slope)/d)/2
  ⟨0,risk,u*(1+a.intercept),u*(a.slope-1)+(-1)*(stamp*(-1)),u*(-1),
    u*((-1)*(1-a.slope))+(-1)*(stamp*(-1)),risk*(-1),
    fun k => u*ticketsLeft i i q a k,0,zeroP⟩

theorem seen_line (o : List Nat) (i : Index) (q stamp : Rat) (last : Bool) (a : Row) :
    stampedLine i q stamp (observedCharge o i last) a=
      ⟨seenRegister i q stamp a,seenFee o i stamp last⟩ := by
  rw [stampedLine,linear_explicit,observed_vector]
  simp only [Fee.minus,Fee.plus,Fee.times,feature,headBody,seenRegister,zeroP,zeroCash,zeroRow,
    seenFee,Rat.add_zero,Rat.zero_add,Rat.mul_one,Rat.mul_zero]
  rfl

theorem live_time (i : Index) (q : Rat) (a : Row) :
    basicLine ((feature (.remain i)).times q) (liveTrial i q) a=
      ⟨normalVector (unitAt i q) zeroP a,⟨zeroP,unitAt i (capRate q),zeroP⟩⟩ := by
  have e : (feature (.remain i)).times q=twoSets (unitAt i q) zeroP := by
    rw [unit_time,localFee,twoSets,unit_none];rfl
  have k : (twoSets (unitAt i q) zeroP).price=zeroCash := rfl
  have r := cash_zero _ k a
  rw [basicLine,e,Fee.plus]
  simp only [normal_eval,r,liveTrial,feature,Fee.times,zeroP,zeroCash,zeroRow,
    Rat.add_zero,Rat.zero_add,Rat.mul_zero,single_mul]
  rfl

end OnlineRTSP.Deterministic.Columns


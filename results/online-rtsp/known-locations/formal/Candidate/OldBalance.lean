import Candidate.VisibleBatch
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
theorem everywhere (g : Index→Bool) :
    feeSum (fun i => if g i then feature (.old i) else zeroFee)=
    ⟨zeroRow,⟨enabled g,zeroP,zeroP⟩⟩ := by
  let val := fun i => Tax.mk 0 0 (enabled g i) 0
  have h (i) : (if g i then feature (.old i) else zeroFee)=localFee i (val i) := by
    simp only [val,enabled]
    split <;> simp only [feature,localFee,zeroFee,unit_none,zeroRow,zeroCash]
  have e := four_units val
  rw [show (fun i => if g i then feature (.old i) else zeroFee)=
    (fun i => localFee i (val i)) from funext h,e]
  rfl

def coreQ (n : Nat) (i : Index) (q : Rat) (j : Index) (a : Row) : Record16 :=
  ⟨0,0,1,(-1)+a.slope,-1,-1,0,
    fun k =>
      a.intercept*(enabled (inner n) k+(-1)*reserveAt i q k)+
      a.slope*((-1)*(enabled (outside n) k+reserveAt i q k))+
      (-1)*(a.discount*(unitAt j 1 k+(-1)*(if i=j then reserveAt i q k else 0))),
    0,zeroP⟩

theorem core_issued (n : Nat) (i : Index) (q : Rat) (j : Index) (a : Row) :
    mixCore n i q j a=⟨coreQ n i q j a,zeroCash⟩ := by
  unfold coreQ reserveAt
  by_cases z : i=j <;>
    simp only [mixCore,selected_run,twoSets,feature,Fee.plus,Fee.minus,Fee.times,
      zeroFee,z,ite_true,ite_false,zeroP,zeroCash,zeroRow,Rat.mul_zero,Rat.mul_one,
      Rat.zero_add,Rat.add_zero] <;> rfl

def localTax (b : Bool) (q : Rat) : Tax :=
  if b then ⟨q-1,3/2-q,q,1-q⟩ else ⟨0,0,capRate q,0⟩

theorem part_display (i : Index) (q : Rat) (b : Bool) :
    partPrice i q b=localFee i (localTax b q) := by
  cases b
  · exact unit_basic ..
  · exact unit_install ..

def paidMix (n : Nat) (i : Index) (q r : Rat) (b : Bool) : Cash :=
  ⟨fun k => unitAt i (localTax b q).old k+r*(3/2*enabled (outside n) k),
    zeroP,unitAt i (localTax b q).held⟩

def mixArray (n : Nat) (i : Index) (q r : Rat) (b : Bool) (j : Index) (a : Row) : Record16 :=
  let u := 1/denominator i j a
  let w := coreQ n i q j a
  ⟨0,0,u,u*w.F,u*(-1),u*(-1),0,fun k =>
    u*(w.remain k+max 0 (1-r*denominator i j a)*enabled (outside n) k)+
      unitAt i (localTax b q).remain k,0,unitAt i (localTax b q).mass⟩

theorem mix_issue (n : Nat) (i : Index) (q r : Rat) (b : Bool) (j : Index) (a : Row) :
    mixLine n i q r b j a=⟨mixArray n i q r b j a,paidMix n i q r b⟩ := by
  simp only [mixLine,core_issued,selected_run,part_display,bigPrice,everywhere,Fee.plus,Fee.times,
    zeroP,zeroCash,zeroRow,twoSets,localFee,mixArray,coreQ,paidMix,
    Rat.zero_add,Rat.add_zero,Rat.mul_zero,Rat.mul_one]
  rfl

end OnlineRTSP.Deterministic.Columns


import Candidate.ChargeFrame
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

def totalN (l : List A) (f : A→Nat) := l.foldr (fun a x => f a+x) 0
def feeSumAt (l : List A) (f g : A→Nat) (j : Nat) :=
  totalN l (fun x => read (f x) j*g x)
def feeTotal (l : List A) (f g : A→Nat) :=
  totalN l (fun x => f x*g x)

theorem grid_total (a : ∀ x∈l,payable n (f x)=true) (g : A→Nat) :
    grid (List.range n) (feeSumAt l f g)=feeTotal l f g := by
  induction l with
  | nil =>
    have e := repeated (List.range n) 0
    rw [repeatDigit,Nat.zero_mul] at e
    exact e.symm
  | cons i l ih =>
    have t : feeSumAt (i::l) f g = fun j => read (f i) j*g i+feeSumAt l f g j := rfl
    rw [t,grid_add,grid_times,read_complete (a i (.head _)),ih (fun k m => a k (.tail _ m))]
    rfl

theorem fee_bound (a : ∀ x∈l,payable n (f x)=true) (g : A→Nat) (q : i<n) :
    feeSumAt l f g i≤2*padding*totalN l g := by
  induction l with
  | nil => exact (Nat.zero_le _)
  | cons x l ih =>
    change read (f x) i*g x+feeSumAt l f g i≤2*padding*(g x+totalN l g)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (read_size (a x (.head _)) q))
      (ih (fun y m => a y (.tail _ m)))

def boundedFees (l : List A) (f g : A→Nat) (n bound : Nat) :=
  (l.all (fun i => payable n (f i))) && decide (2*padding*totalN l g<flag) &&
    decide (bound<radix) && checked n (feeTotal l f g) (repeatDigit bound n)

theorem fee_read (ok : boundedFees l f g n x=true) (m : i<n) : feeSumAt l f g i≤x := by
  obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨k,cap⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨q,p⟩ := Bool.and_eq_true_iff.mp k
  have a : ∀ i∈l,payable n (f i)=true := List.all_eq_true.mp q
  have pick := List.mem_range.mpr m
  apply checked_le (l:=List.range n) (f:=feeSumAt l f g) (g:=fun _ => x)
    (fun _ u => Nat.lt_of_le_of_lt (fee_bound a _ (List.mem_range.mp u)) (of_decide_eq_true p))
    (fun _ _ => of_decide_eq_true cap) _ i pick
  rw [grid_total a,←repeated,List.length_range];exact t

theorem fee_rat (l : List A) (f g : A→Nat) (i : Nat) :
    sumOn l (fun x => (g x:Rat)*priceAt (read (f x) i))=
    ((feeSumAt l f g i:Rat)-((totalN l g*padding:Nat):Rat))/1000000000000 := by
  induction l with
  | nil => simp only [sumOn,feeSumAt,totalN,List.foldr_nil,Nat.zero_mul];grind
  | cons x l ih =>
    change (g x:Rat)*priceAt (read (f x) i)+sumOn l (fun y => (g y:Rat)*priceAt (read (f y) i))=
      (((read (f x) i*g x+feeSumAt l f g i:Nat):Rat)-(((g x+totalN l g)*padding:Nat):Rat))/
        1000000000000
    rw [ih]
    simp only [priceAt,Rat.natCast_add,Rat.natCast_mul]
    grind

end OnlineRTSP.Deterministic.Columns


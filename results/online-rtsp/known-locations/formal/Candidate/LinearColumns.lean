import Candidate.BasicWeight
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def directionF (a : Row) := (1/(1+a.intercept))*(a.slope-1)
def directionV (a : Row) := (1/(1+a.intercept))*(-1)
def directionQ (f : Bool) (q : Rat) (a : Row) :=
  1/(1+a.intercept)*((-1)*((a.intercept+a.slope)*q))+(installedAt f q).remain

def flatLine (f : Bool) (q : Point) (a : Row) : Record16 :=
  ⟨0,0,1,directionF a,directionV a,directionV a,0,
    fun i => directionQ f (q i) a,0,fun i => (installedAt f (q i)).mass⟩

def flatCash (f : Bool) (q : Point) : Cash :=
  ⟨fun i => (installedAt f (q i)).old,zeroP,fun i => (installedAt f (q i)).held⟩

def bulkRows (f : Bool) (q : Point) := basicLine (bulkTime q) (bulkLoss f q)

theorem bulk_actual (f : Bool) (q : Point) (a : Row) :
    bulkRows f q a=⟨flatLine f q a,flatCash f q⟩ := by
  simp only [bulkRows,basicLine,bulk_witness,bulk_tax,normalized,feature,across,Fee.times,
    Fee.minus,Fee.plus,zeroRow,zeroCash,zeroP,flatLine,flatCash,directionF,directionV,
    directionQ,Rat.mul_zero,Rat.zero_add,Rat.add_zero,Rat.mul_one]
  rfl

def painted (f : Bool) (q : Rat) := repeatDigit (ticket (installedAt f q).mass) ordinary.length
def emptyBar := repeatDigit (ticket 0) ordinary.length
def fixedBar := repeatDigit (ticket 1) ordinary.length

def bulkSheet (f : Bool) (q : Point) (f0 v : Nat) (r : Four Nat) : Sheet :=
  ⟨ordinary.length,[emptyBar,emptyBar,fixedBar,f0,v,v,emptyBar,r 0,r 1,r 2,r 3,emptyBar,
    painted f (q 0),painted f (q 1),painted f (q 2),painted f (q 3)]⟩

structure Quota (f : Bool) (q : Rat) (code : Nat) : Prop where
  column : Packed ordinary (directionQ f q) code
  mass : valid (installedAt f q).mass=true

theorem quota_test {f : Bool} {q : Rat} {v : Nat} (ok : laneTest ordinary (directionQ f q) v=true)
    (nn : valid (installedAt f q).mass=true) : Quota f q v := ⟨pack ok,nn⟩

theorem compact_bulk {f : Bool} {q : Point} {f0 v : Nat} {r : Four Nat}
    (first : Packed ordinary directionF f0) (next : Packed ordinary directionV v)
    (marked : ∀ i, Quota f (q i) (r i)) :
    Sealed ordinary (flatLine f q) (bulkSheet f q f0 v r) := by
  have x0 : Packed ordinary (fun _ => 0) emptyBar := repeatValue (by decide +kernel)
  have x1 : Packed ordinary (fun _ => 1) fixedBar := repeatValue (by decide +kernel)
  have ma (i) : Packed ordinary (fun _ => (installedAt f (q i)).mass) (painted f (q i)) :=
    repeatValue (marked i).mass
  apply Woven.finish
  refine Woven.put x0 (Woven.put x0 (Woven.put x1 (Woven.put first (Woven.put next
    (Woven.put next (Woven.put x0 ?_))))))
  refine Woven.put (marked 0).column (Woven.put (marked 1).column
    (Woven.put (marked 2).column (Woven.put (marked 3).column (Woven.put x0 ?_))))
  exact Woven.put (ma 0) (Woven.put (ma 1) (Woven.put (ma 2) (Woven.put (ma 3) Woven.start)))

theorem priced_bulk {f : Bool} {q : Point} {f0 v : Nat} {r : Four Nat}
    (first : Packed ordinary directionF f0) (next : Packed ordinary directionV v)
    (marked : ∀ i, Quota f (q i) (r i)) (fee : money (flatCash f q) u=true) :
    Rows (ordinary.map (bulkRows f q)) (bulkSheet f q f0 v r) u := by
  have k : Sealed ordinary (fun i => (bulkRows f q i).line) (bulkSheet f q f0 v r) := by
    have eq : (fun i => (bulkRows f q i).line)=flatLine f q := by
      funext i;rw [bulk_actual]
    rw [eq];exact compact_bulk first next marked
  exact priced (l:=ordinary) (F:=bulkRows f q) (v:=flatCash f q) (u:=u) k
    (by intro e;exact Bool.false_ne_true (congrArg List.isEmpty e))
    (fun a _ => congrArg Fee.price (bulk_actual f q a)) fee

end OnlineRTSP.Deterministic.Columns


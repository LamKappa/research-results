import Candidate.SafeDigits
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

def offset : Nat := 25600000000000000
def padding : Nat := 288230376151711744
def step : Nat := 10000000000000000
def bound1 : Nat := offset*offset+2*offset+1
def ticket (x : Rat) := (floorD x+(offset:Int)).toNat
def valid (x : Rat) := decide (-(offset:Int) ≤ floorD x ∧ floorD x ≤ (offset:Int))
def priceAt (x : Nat) := ((x:Rat)-(padding:Rat))/1000000000000

set_option maxHeartbeats 60000

theorem terms_ok {a : Rat} (p : valid a=true) :
    -(offset:Int)≤floorD a ∧ floorD a≤(offset:Int) := by
  unfold valid at p
  exact of_decide_eq_true p

theorem shift_generic (n : Nat) (a : Int) (bound : -(n:Int)≤a ∧ a≤(n:Int)) :
    (a+n).toNat≤2*n ∧ ((a+n).toNat:Int)=a+n := by omega

theorem shifted {a : Rat} (k : valid a=true) :
    ticket a≤2*offset ∧ (ticket a:Int)=floorD a+(offset:Int) :=
  shift_generic _ _ (terms_ok k)

theorem abs_bound (n : Nat) (a : Int) (h : -(n:Int)≤a ∧ a≤(n:Int)) :
    magnitude a≤(n:Int) := by unfold magnitude;split <;> omega

theorem one_column (n a b : Nat) (x y : Int) (p : (a:Int)=x+n) (q : (b:Int)=y+n)
    (r : magnitude x≤(n:Int)) (u : magnitude y≤(n:Int)) :
    conservative x y≤((a*b+(n*n+2*n+1):Nat):Int)-(((a+b)*n:Nat):Int) := by
  simp only [conservative,Int.natCast_add,Int.natCast_mul,p,q]
  grind

theorem column_bound {a b : Rat} (s : valid a=true) (t : valid b=true) :
    conservative (floorD a) (floorD b) ≤
      ((ticket a*ticket b+bound1:Nat):Int)-(((ticket a+ticket b)*offset:Nat):Int) :=
  one_column offset _ _ _ _ (shifted s).2 (shifted t).2
    (abs_bound _ _ (terms_ok s)) (abs_bound _ _ (terms_ok t))

def features : List (Record16→Rat) :=
  [Record16.origin,Record16.x,Record16.R,Record16.F,Record16.V,Record16.sigma,Record16.y,
    fun a => a.remain 0,fun a => a.remain 1,fun a => a.remain 2,fun a => a.remain 3,
    Record16.reserve,fun a => a.masses 0,fun a => a.masses 1,fun a => a.masses 2,fun a => a.masses 3]

abbrev Coord := Record16→Rat

def covered (a : Record16) (fields : List Coord := features) := fields.all (fun v => valid (v a))

def dotNat (a b : Record16) (fields : List Coord := features) :=
  fields.foldr (fun v n => ticket (v a)*ticket (v b)+n) 0

def norm (a : Record16) (fields : List Coord := features) :=
  fields.foldr (fun v n => ticket (v a)+n) 0

def exactDot (a b : Record16) (fields : List Coord := features) :=
  fields.foldr (fun v n => conservative (floorD (v a)) (floorD (v b))+n) 0

theorem exact_all (a b : Record16) : exactDot a b=up16 a b := by
  simp only [exactDot,features,List.foldr_cons,List.foldr_nil,up16,up4,Int.add_assoc,Int.add_zero]

theorem combine_column (x y : Int) (u v r s n a c k : Nat)
    (p : x≤((u*v+c:Nat):Int)-(((u+v)*n:Nat):Int))
    (q : y≤((a+k*c:Nat):Int)-(((r+s)*n:Nat):Int)) :
    x+y≤((u*v+a+(k+1)*c:Nat):Int)-(((u+r+(v+s))*n:Nat):Int) := by
  simp only [Int.natCast_mul,Int.natCast_add] at *
  grind

theorem projected {a b : Record16} {xs : List Coord}
    (x : covered a xs=true) (y : covered b xs=true) :
    exactDot a b xs ≤
      ((dotNat a b xs+xs.length*bound1:Nat):Int)-(((norm a xs+norm b xs)*offset:Nat):Int) := by
  induction xs with
  | nil => simp [dotNat,norm,exactDot]
  | cons v l ih =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp x
    obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp y
    have w := column_bound p r
    have h := ih q s
    exact combine_column _ _ _ _ _ _ _ _ _ _ w h

end OnlineRTSP.Deterministic.Columns


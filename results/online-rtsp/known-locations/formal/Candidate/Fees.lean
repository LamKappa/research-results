import Candidate.Functional

namespace OnlineRTSP.Deterministic
structure Fee where
  line : Record16
  price : Cash

def zeroCash : Cash := ⟨zeroP,zeroP,zeroP⟩
def zeroRow : Record16 := ⟨0,0,0,0,0,0,0,zeroP,0,zeroP⟩
def zeroFee : Fee := ⟨zeroRow,zeroCash⟩

def Fee.value (f : Fee) (z : Record16) (p : Cash) :=
  products f.line z + f.price.pair p

def Fee.asBill (B : Rat) (f : Fee) : Bill := ⟨toForm B f.line,f.price⟩

def Fee.plus (u v : Fee) : Fee :=
  let l := u.line
  let r := v.line
  let fn := fun a b : Point => fun i => a i + b i
  ⟨⟨l.origin+r.origin,l.x+r.x,l.R+r.R,l.F+r.F,l.V+r.V,l.sigma+r.sigma,l.y+r.y,
    fn l.remain r.remain,l.reserve+r.reserve,fn l.masses r.masses⟩,
   ⟨fn u.price.old v.price.old,fn u.price.live v.price.live,fn u.price.reserve v.price.reserve⟩⟩

def Fee.times (t : Rat) (u : Fee) : Fee :=
  let a := u.line
  let fn := fun p : Point => fun i => t*p i
  ⟨⟨t*a.origin,t*a.x,t*a.R,t*a.F,t*a.V,t*a.sigma,t*a.y,
    fn a.remain,t*a.reserve,fn a.masses⟩,
   ⟨fn u.price.old,fn u.price.live,fn u.price.reserve⟩⟩

def Fee.minus (u v : Fee) := u.plus (v.times (-1))

theorem fee_equiv (B : Rat) (u : Fee) (v : Status) (p : Cash) :
    (u.asBill B).due v p = u.value (atStatus B v) p := by
  simp only [Fee.asBill,Bill.due,normalizes,Fee.value]

theorem fee_plus (u v : Fee) (z : Record16) (p : Cash) :
    (u.plus v).value z p = u.value z p + v.value z p := by
  have d (a b c : Point) : dot (fun i => a i+b i) c = dot a c + dot b c := by
    unfold dot;grind
  simp only [Fee.plus,Fee.value,Cash.pair,products,d];grind

theorem fee_times (t : Rat) (u : Fee) (z : Record16) (p : Cash) :
    (u.times t).value z p = t*u.value z p := by
  have d (a c : Point) : dot (fun i => t*a i) c = t*dot a c := by
    unfold dot;grind
  simp only [Fee.times,Fee.value,Cash.pair,products,d];grind

theorem fee_minus (u v : Fee) (z : Record16) (p : Cash) :
    (u.minus v).value z p = u.value z p - v.value z p := by
  rw [Fee.minus,fee_plus,fee_times];grind

theorem fee_zero (z : Record16) (p : Cash) : zeroFee.value z p = 0 := by
  simp only [Fee.value,zeroFee,zeroRow,zeroCash,Cash.pair,products,dot,zeroP]
  grind

inductive Feature where
 | one | x | R | F | V | sigma | y
 | remain (i : Index)
 | reserve
 | mass (i : Index)
 | old (i : Index)
 | live (i : Index)
 | held (i : Index)

def valAt (z : Record16) (p : Cash) : Feature → Rat
  | .one => z.origin
  | .x => z.x
  | .R => z.R
  | .F => z.F
  | .V => z.V
  | .sigma => z.sigma
  | .y => z.y
  | .remain i => z.remain i
  | .reserve => z.reserve
  | .mass i => z.masses i
  | .old i => p.old i
  | .live i => p.live i
  | .held i => p.reserve i

def feature : Feature → Fee
  | .one => ⟨{zeroRow with origin:=1},zeroCash⟩
  | .x => ⟨{zeroRow with x:=1},zeroCash⟩
  | .R => ⟨{zeroRow with R:=1},zeroCash⟩
  | .F => ⟨{zeroRow with F:=1},zeroCash⟩
  | .V => ⟨{zeroRow with V:=1},zeroCash⟩
  | .sigma => ⟨{zeroRow with sigma:=1},zeroCash⟩
  | .y => ⟨{zeroRow with y:=1},zeroCash⟩
  | .remain i => ⟨{zeroRow with remain:=unitAt i 1},zeroCash⟩
  | .reserve => ⟨{zeroRow with reserve:=1},zeroCash⟩
  | .mass i => ⟨{zeroRow with masses:=unitAt i 1},zeroCash⟩
  | .old i => ⟨zeroRow,{zeroCash with old:=unitAt i 1}⟩
  | .live i => ⟨zeroRow,{zeroCash with live:=unitAt i 1}⟩
  | .held i => ⟨zeroRow,{zeroCash with reserve:=unitAt i 1}⟩

theorem fee_feature (z : Record16) (p : Cash) (a : Feature) :
    (feature a).value z p = valAt z p a := by
  have z0 (v : Point) : dot zeroP v = 0 := by unfold dot zeroP;grind
  have z1 (v : Point) (i : Index) : dot (unitAt i 1) v = v i := by
    rw [dot_swap,dot_unit];grind
  cases a <;> simp only [feature,Fee.value,products,Cash.pair,zeroRow,zeroCash,z0,z1,valAt] <;> grind

def feeSum (f : Index → Fee) :=
  ((f 0).plus (f 1)).plus ((f 2).plus (f 3))

theorem fee_sum (f : Index → Fee) (z : Record16) (p : Cash) :
    (feeSum f).value z p = total (fun i => (f i).value z p) := by
  simp only [feeSum,fee_plus,total];grind

def feeTerm (B w : Rat) (xs : List Fee) : Term :=
  ⟨w,fun b => ∃ f ∈ xs, b=f.asBill B⟩

theorem fee_fails {w B : Rat} {x : Status} {p : Cash} {xs : List Fee} :
    (feeTerm B w xs).fails x p ↔ ∃ f ∈ xs, 0 ≤ f.value (atStatus B x) p := by
  constructor
  · rintro ⟨b,⟨f,m,rfl⟩,h⟩
    rw [fee_equiv] at h
    exact ⟨f,m,h⟩
  · rintro ⟨f,m,h⟩
    exact ⟨_,⟨f,m,rfl⟩,by rw [fee_equiv];exact h⟩

end OnlineRTSP.Deterministic

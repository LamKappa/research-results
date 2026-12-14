/-!
The local offers, exactly over rationals. At depth 1 the slots
are the two edges p and q. From depth 2 on, slots 0,1,2,3 are the four
chains in L,R,X,U order. No rounding enters these definitions.
-/
namespace ST.Local

def hm : Nat → Rat
  | 0 => 0
  | n+1 => hm n + 1 / ((n:Rat)+1)

def inv (n : Nat) : Rat := 1/(n:Rat)
def gap (n : Nat) := inv (n-1) - inv n
def side (i : Nat) := i / 4
def fstArm (i : Nat) := side i + 2 * (i / 2 % 2)
def sndArm (i : Nat) := 1-side i + 2 * (i % 2)
def other (i : Nat) := if i < 2 then i+2 else i-2

/-- The k+1 incoming index in the star estimate charges p as well. -/
def original (k i h s : Nat) : Rat :=
  if h = 1 then (if s = side i then hm (k+1)-1 else 0)
  else if s = fstArm i then hm (h+k) - hm (h-1)
  else if s = sndArm i then inv h else 0

def star (k i h s : Nat) : Rat :=
  if h = 1 then (if s = side i then hm (k+2)-1 else 1/2)
  else if s = fstArm i then hm (h+k+1)-hm (h-1) else 0

def mean (k h : Nat) : Rat :=
  if h = 1 then (hm (k+1)-1)/2
  else inv h/2+(hm (h+k)-hm h)/4

def offer (k i h s : Nat) : Rat :=
  mean k h - if i < 8 then original k i h s else star k (2*(i-8)) h s

/-- Tax and slope rule, d=3+nx+nu. -/
def tax (d : Nat) : Nat → Rat
  | 0 => 0
  | n+1 =>
     if n+1 ≤ 3 then 0 else
       ((n-1:Nat):Rat) / (↑(d+(n-1):Nat) : Rat) * (tax d n + gap (n+1))

def fee (i d h s : Nat) : Rat :=
  if 2 ≤ h ∧ s = sndArm i then tax d h else 0

def ga (i h s : Nat) : Rat :=
  if 2 ≤ h ∧ s = fstArm i then gap (h+1) else 0
def gr (i h s : Nat) : Rat :=
  if 2 ≤ h ∧ s = sndArm i then gap h else 0

def slide (i h s : Nat) : Rat :=
  if h = 1 then (if s = side i then 1/2 else -(1/2))
  else if s = fstArm i then inv h
  else if s = sndArm i then -inv (max 3 h) else 0

def root (i h s : Nat) : Rat :=
  if h = 1 then (if s = side i then 1/2 else 1) else 0

def deep (slot h s t : Nat) : Rat :=
  if 2 ≤ h ∧ s = slot then inv t else 0

def mTerm (i u h s : Nat) : Rat :=
  root i h s + deep (sndArm i) h s (h-1) -
    deep (other (fstArm i)) h s (min (u+1) (h-1))

def nTerm (i v h s : Nat) : Rat :=
  root i h s + deep (fstArm i) h s h -
    deep (other (sndArm i)) h s (min (v+1) (h-1))

def altTerm (i v h s : Nat) : Rat :=
  ga i h s + deep (sndArm i) h s (h-1) -
    deep (other (sndArm i)) h s (min (v+1) (h-1))

/-- 16 choices of two protected prefix lengths, each in 8 orientations.
The last condition of the minimum is a maximum, hence its two rows. -/
def piece (i u v mode h s : Nat) : Rat :=
  let d := 3+u+v
  let w := match mode with
    | 0 => ga i h s
    | 1 => slide i h s
    | 2 => mTerm i u h s
    | 3 => nTerm i v h s + gr i h s
    | 4 => nTerm i v h s
    | _ => altTerm i v h s
  (w - fee i d h s) / (↑(d+(if mode = 1 then 1 else 0):Nat) : Rat)

def action (a u h s : Nat) :=
  offer 1 (a%8) h s + piece (a%8) (a/32) (a/8%4) u h s

def coef (r h s : Nat) : Rat :=
  if r < 12 then offer 1 r h s
  else if r < 24 then offer 3 (r-12) h s
  else if r < 31 then offer 1 (r-23) h s - offer 1 0 h s
  else if r < 799 then action ((r-31)/6) ((r-31)%6) h s
  else 0

def rate1 : Nat := 218772100
def rate3 : Nat := 12491160
def endpoint : Nat := 1000000000
def den : Nat := 3519823507200

def beta : Nat → Int
  | 1 => -500
  | 2 => 1686724
  | 3 => -32196
  | 4 => -451891
  | 5 => -675063
  | 6 => -952971
  | 7 => -1253605
  | 8 => -1475381
  | 9 => -1677901
  | 10 => -2001858
  | 11 => -2185390
  | _ => -2340674

def depth (i : Nat) := if i<2 then 1 else (i-2)/4+2
def slot (i : Nat) := if i<2 then i else (i-2)%4

def col (r i : Nat) : Rat :=
  if i<46 then coef r (depth i) (slot i)
  else if i=46 then (if r<12 ∨ 31≤r ∧ r<799 then -1 else 0)
  else if 12≤r ∧ r<24 then -1 else 0

def rhs (i : Nat) : Int :=
  if i < 46 then beta (depth i) else if i = 46 then -(rate1:Int) else -(rate3:Int)

end ST.Local

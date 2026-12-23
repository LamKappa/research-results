import Candidate.CenterFinish
import Candidate.PositiveBalances
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

abbrev Station (V : Type) := V × List V × Rat × Bool

def requirements (a : Station V) := promises a.2.2.2 a.1 a.2.1
def sizeOfList (l : List (Station V)) := sumOn l (fun a => a.2.2.1)

def topBasis (r v : Rat) := if 0<r then r else v
def lead : List (Station V) → Rat
  | [] => 0
  | a::l => topBasis a.2.2.1 (lead l)

def spares (b H time : Rat) (flat : Bool) (left : List V) : Output V :=
  ((time,[],left),flat,b,H,0,[])

def bare (g : Book) (d : Space V) (pool : List V) (π : V → Rat) (a : Station V)
    (mode : Bool) (time R b H : Rat) : Output V :=
  if 0<a.2.2.1 then allot g d pool a.1 π mode a.2.1 time R b H a.2.2.1
  else spares b H time mode a.2.1

def handle (g : Book) (d : Space V) (pool : List V) (π : V → Rat) (a : Station V)
    (mode : Bool) (time R b H : Rat) : Output V :=
  let x := bare g d pool π a mode time R b H
  (settleArea d a.1 π a.2.2.2 x.1,x.2)

def extra (d : Space V) (a : Station V) :=
  Refill.gap (via d a.1 a.1 a.2.1) a.2.2.1

def leak (d : Space V) (vs : List V) (a : Station V) :=
  if 0<a.2.2.1 then floatBudget 0 (Geo.diameter d vs)+3*extra d a
  else via d a.1 a.1 a.2.1

structure Qualified (pool vs : List V) (a : Station V) (R b H : Rat) : Prop where
  jobs : Refill.Standing pool vs a.2.1 a.1
  positive : 0≤a.2.2.1
  left : a.2.2.1≤R
  cash : 0≤b
  limit : b≤R/2
  credit : 0≤H

structure StopWith {V : Type} [DecidableEq V] (d : Space V) (pool vs : List V)
    (π : V → Rat) (a : Station V) (mode : Bool) (time R b H : Rat) (v : Output V) (ask : Rat → Rat) : Prop where
  run : Refill.Closed d a.1 (requirements a) π time v.1
  clock : 0≤v.2.2.1 ∧ v.2.2.1≤b ∧ v.2.2.1≤(R-a.2.2.1)/2 ∧ 0≤v.2.2.2.1
  waited : time+(b-v.2.2.1)≤v.1.1
  durable : v.1.2.2≠[] → ∃ x ∈ v.1.2.2, v.1.1<π x
  real : Dated d pool a.1 a.2.1 π time b v.1.1 (audit v)
  roomread : solvent (audit v)
  uses : Transfers b H v.2.2.1 v.2.2.2.1 (audit v) ∨ v.2.2.1=b ∧ v.2.2.2.1=H
  pays : ∀ r', ask r'≤earned v+toGo v (R-a.2.2.1) r'
  charge : v.1.1-(time+(b-v.2.2.1))+via d a.1 a.1 v.1.2.2 ≤
    a.2.2.1-earned v+leak d vs a

abbrev StationFacts {V : Type} [DecidableEq V] (d : Space V) (pool vs : List V)
    (π : V → Rat) (a : Station V) (mode : Bool) (time R b H : Rat) (v : Output V) :=
  StopWith d pool vs π a mode time R b H v (fun r' => nextBill mode R b H (topBasis a.2.2.1 r'))

variable {a0 : Station V}
theorem Qualified.current (h : Qualified pool vs a0 R b H) (pos : 0<a0.2.2.1)
    (d : Space V) (π : V → Rat) (time : Rat) :
    Current R b H a0.2.2.1 (Refill.quote d pool a0.1 a0.2.1 π time) :=
  ⟨pos,h.left,h.cash,h.limit,h.credit,(h.jobs.measured d π time).1⟩

theorem Qualified.nonzero (h : Qualified pool vs a0 R b H) (pos : 0<a0.2.2.1)
    (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y) (π : V → Rat) (time : Rat) (flat : Bool) :
    StationFacts d pool vs π a0 flat time R b H (handle g d pool π a0 flat time R b H) := by
  let u := allot g d pool a0.1 π flat a0.2.1 time R b H a0.2.2.1
  have w := allocated f strict h.jobs (h.current pos d π time) flat
  have ⟨c,p,l,x⟩ := settled_area w.visit a0.2.2.2
  rw [handle,bare,ite_eq_left pos]
  refine ⟨c,⟨w.timeLeft,w.used,w.space,w.nextH⟩,Rat.le_trans w.waited p,x,
    w.readings.finish p,affordable f h.jobs (h.current pos d π time) flat (2*holdLimit+2) 0,.inl w.credit,?_,?_⟩
  · intro x;rw [topBasis,ite_eq_left pos];exact w.value x
  · let j := settleArea d a0.1 π a0.2.2.2 u.1
    change j.1+via d a0.1 a0.1 j.2.2=u.1.1+via d a0.1 a0.1 u.1.2.2 at l
    have q : u.1.1-(time+(b-u.2.2.1))+via d a0.1 a0.1 u.1.2.2 ≤
        a0.2.2.1-earned u+floatBudget 0 (Geo.diameter d vs)+3*extra d a0 := w.cost
    change j.1-(time+(b-u.2.2.1))+via d a0.1 a0.1 j.2.2 ≤ a0.2.2.1-earned u+leak d vs a0
    rw [leak,ite_eq_left pos];grind

end OnlineRTSP.Listing


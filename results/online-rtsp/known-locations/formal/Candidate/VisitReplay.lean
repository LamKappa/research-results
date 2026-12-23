import Candidate.WalkLedger
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}
variable {a0 : Station V} {stations rest : List (Station V)}
    {parts : V → List V} {home x y : V} {trace : List (Output V)}

abbrev State (V : Type) := V × Rat × Bool × Rat × Rat × Rat
abbrev Leg (V : Type) := State V × Station V
abbrev Record (V : Type) := State V × List (Leg V)

def readLeg (g : Book) (d : Space V) (pool : List V) (π : V → Rat) (leg : Leg V) :=
  let q := leg.1
  handle g d pool π leg.2 q.2.2.1 (q.2.1+d.d q.1 leg.2.1) q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2

def jump (g : Book) (d : Space V) (pool : List V) (π : V → Rat) (a : Station V)
    (q : State V) : State V :=
  let v := readLeg g d pool π (q,a)
  (a.1,v.1.1,v.2.1,q.2.2.2.1-a.2.2.1,v.2.2.1,v.2.2.2.1)

def frame (g : Book) (d : Space V) (pool : List V) (π : V → Rat) :
    State V → List (Station V) → Record V
  | u,[] => (u,[])
  | u,a::l =>
    let v := frame g d pool π (jump g d pool π a u) l
    (v.1,(u,a)::v.2)

def pushFrame (g : Book) (d : Space V) (pool : List V) (π : V → Rat)
    (j : Record V) (a : Station V) : Record V :=
  (jump g d pool π a j.1,j.2++[(j.1,a)])

def driveLeg (g : Book) (d : Space V) (pool : List V) (π : V → Rat) (l : Leg V) :=
  Drive.go l.1.2.1 l.2.1::(readLeg g d pool π l).1.2.1

def replay (g : Book) (d : Space V) (pool : List V) (π : V → Rat) (home : V)
    (jobs : Record V) : Trip V :=
  let last := goHome d jobs.1.1 home jobs.1.2.1
  (last.1,jobs.2.flatMap (driveLeg g d pool π)++last.2.1,jobs.2.map (readLeg g d pool π))

theorem frame_extend (g : Book) (d : Space V) (pool : List V) (π : V → Rat)
    (u : State V) (l : List (Station V)) (a : Station V) :
    frame g d pool π u (l++[a])=pushFrame g d pool π (frame g d pool π u l) a := by
  induction l generalizing u with
  | nil => rfl
  | cons y l ih =>
    rw [List.cons_append,frame,ih]
    rfl

theorem replayed (g : Book) (d : Space V) (pool : List V) (π : V → Rat) (home : V)
    (stations : List (Station V)) (x : V) (time : Rat) (flat : Bool) (b H : Rat) :
    replay g d pool π home (frame g d pool π (x,time,flat,sizeOfList stations,b,H) stations)=
      walk g d pool π home stations x time flat b H := by
  induction stations generalizing x time flat b H with
  | nil => rfl
  | cons a l ih =>
    let u := (x,time,flat,sizeOfList (a::l),b,H)
    let z := handle g d pool π a flat (time+d.d x a.1) (sizeOfList (a::l)) b H
    have e : jump g d pool π a u=(a.1,z.1.1,z.2.1,sizeOfList l,z.2.2.1,z.2.2.2.1) := by
      change (a.1,z.1.1,z.2.1,sizeOfList (a::l)-a.2.2.1,z.2.2.1,z.2.2.2.1)=_
      rw [remove_size]
    have t := ih a.1 z.1.1 z.2.1 z.2.2.1 z.2.2.2.1
    rw [walk]
    rw [←t]
    change replay g d pool π home (frame g d pool π u (a::l))=_
    rw [frame,e]
    simp only [replay,List.map_cons,List.flatMap_cons,driveLeg,List.cons_append,
      List.append_assoc,connect,List.nil_append];rfl

end OnlineRTSP.Listing


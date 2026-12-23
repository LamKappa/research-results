import Candidate.StationZero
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

def Admissible (pool : List V) (parts : V → List V) (l : List (Station V)) :=
  ∀ a ∈ l, Refill.Standing pool (parts a.1) a.2.1 a.1 ∧ 0≤a.2.2.1

def Feasible (l : List (Station V)) (b H : Rat) := 0≤b ∧ b≤sizeOfList l/2 ∧ 0≤H

def spare (trace : List (Output V)) := trace.flatMap (fun z => z.1.2.2)
def rewards (trace : List (Output V)) := sumOn trace earned
def journal (trace : List (Output V)) := trace.map audit

def rings (d : Space V) (l : List (Station V)) (trace : List (Output V)) :=
  sumOn (l.zip trace) (fun z => via d z.1.1 z.1.1 z.2.1.2.2)
def leakage (d : Space V) (parts : V → List V) (l : List (Station V)) :=
  sumOn l (fun a => leak d (parts a.1) a)
def driveLength (d : Space V) (x y : V) (l : List (Station V)) :=
  via d x y (l.map Prod.fst)

abbrev Trip (V : Type) := Rat × Drive.Script V × List (Output V)
def goHome (d : Space V) (x y : V) (time : Rat) : Trip V :=
  (time+d.d x y,[Drive.go time y],[])
def connect (a : V) (time : Rat) (u : Output V) (z : Trip V) : Trip V :=
  (z.1,[Drive.go time a]++(u.1.2.1++z.2.1),u::z.2.2)

def walk (g : Book) (d : Space V) (pool : List V) (π : V → Rat) (home : V) :
    List (Station V) → V → Rat → Bool → Rat → Rat → Trip V
  | [],x,time,_,_,_ => goHome d x home time
  | a::l,x,time,m,b,H =>
    let u := handle g d pool π a m (time+d.d x a.1) (sizeOfList (a::l)) b H
    connect a.1 time u (walk g d pool π home l a.1 u.1.1 u.2.1 u.2.2.1 u.2.2.2.1)

omit [DecidableEq V] in
theorem size_cons (a : Station V) (l : List (Station V)) :
    sizeOfList (a::l)=a.2.2.1+sizeOfList l := rfl

omit [DecidableEq V] in
theorem remove_size (a : Station V) (l : List (Station V)) :
    sizeOfList (a::l)-a.2.2.1=sizeOfList l := by rw [size_cons];grind

omit [DecidableEq V] in
theorem Admissible.total (s : Admissible pool parts stations) : 0≤sizeOfList stations :=
  Network.nn_sum (fun a m => (s a m).2)

omit [DecidableEq V] in
theorem Admissible.tail (s : Admissible pool parts (a0::stations)) :
    Admissible pool parts stations := fun a m => s a (.tail _ m)

omit [DecidableEq V] in
theorem Admissible.here (s : Admissible pool parts (a0::stations))
    (z : Feasible (a0::stations) b H) :
    Qualified pool (parts a0.1) a0 (sizeOfList (a0::stations)) b H := by
  obtain ⟨p,q⟩ := s a0 (.head _)
  refine ⟨p,q,?_,z.1,z.2.1,z.2.2⟩
  rw [size_cons];have := s.tail.total;grind

theorem StopWith.remaining {ask : Rat → Rat}
    (m : StopWith d pool vs π a0 flat time (sizeOfList (a0::stations)) b H out ask) :
    Feasible stations out.2.2.1 out.2.2.2.1 := by
  have k := m.clock.2.2.1;rw [remove_size] at k
  exact ⟨m.clock.1,k,m.clock.2.2.2⟩

inductive PaidTrip {V : Type} [DecidableEq V] (d : Space V) (pool : List V) (parts : V → List V)
    (π : V → Rat) (home : V) :
    List (Station V) → V → Rat → Bool → Rat → Rat → Trip V → Rat → Prop
| nil (x : V) (time : Rat) (flat : Bool) (H : Rat) : PaidTrip d pool parts π home [] x time flat 0 H (goHome d x home time) (nextBill flat 0 0 H 0)
| step {a : Station V} {l : List (Station V)} {x : V} {time : Rat} {flat : Bool} {b H : Rat} {u : Output V} {z : Trip V}
    {ask : Rat → Rat} {due next : Rat}
    (atStop : StopWith d pool (parts a.1) π a flat (time+d.d x a.1) (sizeOfList (a::l)) b H u ask)
    (after : PaidTrip d pool parts π home l a.1 u.1.1 u.2.1 u.2.2.1 u.2.2.2.1 z next)
    (canPay : due≤earned u+next) :
    PaidTrip d pool parts π home (a::l) x time flat b H (connect a.1 time u z) due

abbrev Executes {V : Type} [DecidableEq V] (d : Space V) (pool : List V) (parts : V → List V)
    (π : V → Rat) (home : V) (l : List (Station V)) (x : V) (time : Rat) (flat : Bool)
    (b H : Rat) (result : Trip V) :=
  PaidTrip d pool parts π home l x time flat b H result (nextBill flat (sizeOfList l) b H (lead l))

theorem execution (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (data : Admissible pool parts stations) (z : Feasible stations b H)
    (π : V → Rat) (home x : V) (time : Rat) (flat : Bool) :
    Executes d pool parts π home stations x time flat b H
      (walk g d pool π home stations x time flat b H) := by
  induction stations generalizing x time flat b H with
  | nil =>
    have q := z.2.1;change b≤0/2 at q
    have eq : b=0 := by have := z.1;grind
    rw [eq,walk];exact .nil ..
  | cons a l ih =>
    have r := (data.here z).work f strict π (time+d.d x a.1) flat
    have paid := r.pays (lead l)
    rw [remove_size] at paid
    exact .step r (ih data.tail r.remaining ..) paid

end OnlineRTSP.Listing


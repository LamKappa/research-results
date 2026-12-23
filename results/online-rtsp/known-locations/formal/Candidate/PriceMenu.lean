import Candidate.WaitingQuote
namespace OnlineRTSP.Listing
open Deterministic

structure Code where
  tag : Nat
  steps : Nat
  j : Nat
  chain : Nat
  theta : Nat
  sign : Bool
  deriving DecidableEq, Repr

def Code.t (c : Code) := (c.steps:Rat)/10000
def Code.a (c : Code) := (c.chain:Rat)/10000
def Code.omega (c : Code) := (c.theta:Rat)/100

/-- Tags 0 through 7 encode manuscript types -5 through 2, in this order. -/
def Code.q (c : Code) (p X : Rat) :=
  if c.tag=6 then c.t+(p-c.t)/X else if c.tag=7 then c.t*p else c.t

def Code.tail (c : Code) (p X : Rat) :=
  let B := p-c.q p X*X
  let Y := 1-X
  if Y=0 then c.t else delayed B Y/Y

def Code.M (c : Code) (p X : Rat) := slopeOf c.j (c.tail p X)

def Code.value (c : Code) (p h X w : Rat) :=
  if c.tag=0 then guarantee c.j p h X else
  if c.tag=1 then askWait c.j p h X c.sign else
  if c.tag=2 then h else
  if c.tag=3 then guarantee 6 p h X else
  if c.tag=4 then chordQuote p X (c.q p X) w else
  saleQuote c.j p h X w (c.q p X) (c.tail p X) c.a c.omega c.sign

def Code.OK (c : Code) (p X : Rat) : Prop :=
  let q := c.q p X
  if c.tag=0 then c.j<6 else
  if c.tag=1 then pivot < p ∧ c.j ≤ 6 else
  if c.tag=2 ∨ c.tag=3 then True else
  (0 ≤ q ∧ q ≤ 1 ∧ q*X ≤ p) ∧
  if c.tag=4 then
    1/10000 ≤ q ∧ afterLoss p X (q*X) ≤ initialLoss p X (q*X)
  else
    Permitted c.j (c.tail p X) (p-q*X) (1-X) ∧
    0 ≤ c.a ∧ c.a ≤ c.M p X ∧ 0 ≤ c.omega ∧ (c.a≠0 → 1-Refill.power c.a ≤ q)

def Enabled (i : Nat) (l : List Code) (p h X w : Rat) :=
  (∀ c ∈ l, c.OK p X) ∧ (∃ c ∈ l, guarantee i p h X < c.value p h X w)

def settles : Code := ⟨2,0,0,0,0,false⟩

def pick (l : List Code) (p h X w : Rat) :=
  if p ≤ h then settles else
    (l.find? (fun c => decide (best p h X < c.value p h X w))).getD settles

structure Situation (p h X w : Rat) : Prop where
  live : 0 < X
  cap : X ≤ 1
  current : 0 ≤ p
  room : p ≤ 1/2
  early : 0 ≤ h
  price : 0 ≤ w
  high : w ≤ 1

variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}

variable {c : Code} {l : List Code}


theorem Ratios.situation (s : Ratios R b H r W p h X w) : Situation p h X w :=
  ⟨s.left,s.right,s.slack,s.half,s.saved,s.low,s.high⟩

theorem which (u : Situation p h X w)
    (e : h < p → Enabled (winner p h X) l p h X w) :
    let next := pick l p h X w
    next.OK p X ∧ next.tag≠0 ∧ best p h X ≤ next.value p h X w ∧
    (h < p → next ∈ l ∧ best p h X < next.value p h X w) := by
  dsimp only [pick];split
  · rename_i k
    have z := paid_when_high (winner p h X) u.current u.room (Rat.le_of_lt u.live) u.cap k
    exact ⟨by simp [settles,Code.OK],by decide +kernel,z,fun q => False.elim (by grind)⟩
  · rename_i k
    obtain ⟨valid,c,m,y⟩ := e (by grind)
    cases q : l.find? (fun c => decide (best p h X < c.value p h X w)) with
    | none =>
      have := List.find?_eq_none.mp q c m
      exact False.elim (this (decide_eq_true y))
    | some v =>
      have a := List.mem_of_find?_eq_some q
      have ok := valid _ a
      have head := List.find?_some q
      have wins : best p h X < v.value p h X w := of_decide_eq_true head
      refine ⟨ok,?_,Rat.le_of_lt wins,fun _ => ⟨a,wins⟩⟩
      intro zero;change v.tag=0 at zero
      have r : v.j<6 := by simpa only [Code.OK,zero,ite_true] using ok
      rw [Code.value,ite_eq_left zero] at wins
      have := benchmark r p h X;grind

theorem canonical_tail {Y P : Rat} (lo : 0 < Y) (eq : P*Y=delayed B Y) :
    delayed B Y/Y=P := by rw [←eq,Rat.mul_div_cancel (Rat.ne_of_gt lo)]

end OnlineRTSP.Listing

import RP.Relay.Box
namespace Relay

structure Ticket where
  right : ℚ
  useQ : Bool
  method : Method
  leftWitness : Reply
  rightWitness : Reply

def Ticket.check (b : Box) (left : ℚ) (u : Ticket) : Bool :=
  decide (left ≤ u.right) &&
  b.test u.method u.useQ left u.leftWitness &&
  b.test u.method u.useQ u.right u.rightWitness

def series (b : Box) : ℚ → List Ticket → Bool
 | l, [] => decide (b.endE ≤ l)
 | l, u::us => u.check b l && series b u.right us

inductive Tree where
 | leaf (intervals : List Ticket)
 | price (mid : ℚ) (left right : Tree)
 | level (mid : ℚ) (bottom top : Tree)

def Box.left (b : Box) (m : ℚ) := {b with b := m}
def Box.right (b : Box) (m : ℚ) := {b with a := m}
def Box.bot (b : Box) (m : ℚ) := {b with d := m}
def Box.top (b : Box) (m : ℚ) := {b with c := m}

def Tree.verify : Tree → Box → Bool
 | .leaf ks, b => decide b.legal && series b 0 ks
 | .price a l r,b => l.verify (b.left a) && r.verify (b.right a)
 | .level a l r,b => l.verify (b.bot a) && r.verify (b.top a)

def plain : Box := ⟨0,J,0,1,false⟩
def high : Box := ⟨0,J,1,2,true⟩

def fr (a b : ℕ) := (a:ℚ)/(b:ℚ)
def sc (i : ℕ) := (i:ℚ)/10000000000000

end Relay


import DD.Tile.Fork
/-! The two-internal-child cases. Child prices in positions 44 and 46 are
guarded by the actual distance tests. No rounding at threshold ties. -/
namespace DD.Tile.Signal
open Term Page Kind

def paired (a : Job) := a.i == C && a.j == C
def gate (a : Job) : Term :=
  if a.i == C && a.j != C then (20:ℚ) • (w-W) - (9:ℚ) • u
  else if a.j == C && a.i != C then (20:ℚ) • (w-W) + g + (9:ℚ) • v
  else (2:ℚ) • (w-W) - g

def ways (a : Job) :=
  put a.dual
    (if a.split then facts [x-(6:ℚ) • (w-W),x-(6:ℚ) • (W-w),x-(6:ℚ) • g]
     else either [one ((6:ℚ) • (w-W)-x),one ((6:ℚ) • (W-w)-x),one ((6:ℚ) • g-x)]) ++
  put (!a.split) (facts [if a.way == 0 then -gate a else gate a])

def deficit (a : Job) :=
  z - (1/2:ℚ) • r - (3/4:ℚ) • q - g -
  (if a.i == Z then atom 24 else 0) - (if a.j == Z then (1/2:ℚ) • v + g else 0)

def lowParts (a : Job) :=
  put (a.ty == Z) (
    put (a.i == Z) (small 23 g ((1/2:ℚ) • u) ++ pos 24 ((1/2:ℚ) • u-g) u) ++
      pos 25 (deficit a) z)

def corner (a : Job) : Page :=
  put (paired a) (
    cap (atom 26) (v-w) (u-W) y ++ pos 27 (atom 26) y ++ small 28 u v ++
    small 29 (atom 28) (atom 27) ++
    put (a.ty == N) (
      cap (atom 30) (atom 12-atom 11) (atom 11-atom 12) z ++ small 31 o (u+v-k))) ++
  put (a.ty == N && a.adjacent)
    (pos 30 (if a.i == C then atom 12-v else atom 11-u) z)

def clipped (a : Job) : Page :=
  put (a.lo && (paired a || a.nearC a.way)) (
    cap (atom 32) w W y ++ pos 33 (x-atom 32) x ++ small 34 o (atom 33))

def target (a : Job) := if a.i == C then v else u
def tag (a : Job) := (2:ℚ) • atom 34 - target a
def highStop (a : Job) := if a.way == 1 then W else w
def transfers (a : Job) : Page :=
  put (a.nearC a.way && a.adjacent)
    (if a.i == C then pos 35 (u-W) u ++ small 36 H (atom 35)
     else pos 35 (v-w) v ++ small 36 G (atom 35)) ++
  put (a.hi && a.nearC a.way) (pos 37 (x-highStop a) x ++
      small 38 ((13/20:ℚ) • r) (atom 37)) ++
  put (a.handler a.way) (facts [if a.special then tag a else -tag a])

def withDelay (i : ℕ) (s b : Term) := s + if i == 2 then (1/10:ℚ) • b else 0
def delay (i : ℕ) (s : Term) := (if i == 0 then (3/8:ℚ) else 3/5) • s
def widthPair (a : Job) : Term :=
  (if a.left < 2 then atom 40 else 0) + (if a.right < 2 then atom 41 else 0)

def pairCharges (a : Job) : Page :=
  put a.newTurn (
    cap (atom 39) (withDelay a.left w G) (withDelay a.right W H) y ++
    put (decide (a.left < 2)) (pos 40 (x-atom 39-delay a.left G) x) ++
    put (decide (a.right < 2)) (pos 41 (x-atom 39+g-delay a.right H) y) ++
    small 42 ((13/2000:ℚ) • widthPair a) ((3/5*cE:ℚ) • o))

def dist (rgt : Bool) := d - if rgt then u else v
def rem (rgt : Bool) := if rgt then v else u
def foot (rgt : Bool) := if rgt then y else x
def side (rgt : Bool) := if rgt then rightP else leftP
def channel (rgt : Bool) : ℕ := if rgt then 45 else 43
def act (rgt : Bool) := atom (channel rgt + 1)
def arm (a : Job) (rgt : Bool) := if rgt then a.j else a.i

def alt (l : Job.Label) (rgt : Bool) := (side rgt).mult (meshPrice l.off)
def paid (l : Job.Label) (rgt : Bool) :=
  (side rgt).mult (meshPrice l.onState) - (cE2*l.gain) • atom (channel rgt)
def sign (l : Job.Label) (rgt : Bool) := (l.ratio:ℚ) • dist rgt - rem rgt

def floor (l : Job.Label) (rgt : Bool) :=
  (side rgt).mult (fun p => min (meshPrice l.off p) (meshPrice l.onState p)) -
  (cE2*l.gain) • atom (channel rgt)
def floor2 (l : Job.Label) (rgt : Bool) :=
  (side rgt).mult (fun p => min (meshPrice l.off p)
    (meshPrice l.onState p - cE2*l.gain*p.1/l.ratio))

def request (l : Job.Label) (rgt : Bool) : Page :=
  (side rgt).claims (foot rgt) (rem rgt) 0 ++
  pos (channel rgt) (dist rgt) d ++ facts [rem rgt-atom (channel rgt),
    act rgt - floor l rgt, act rgt - floor2 l rgt] ++
  either [(sign l rgt, act rgt - alt l rgt),(-sign l rgt,act rgt - paid l rgt)]

def childPages (a : Job) (rgt : Bool) :=
  put (arm a rgt != C) (request (a.badge rgt) rgt)

def twins (a : Job) :=
  stem a ++ ways a ++ lowParts a ++ corner a ++ clipped a ++ transfers a ++
    pairCharges a ++ childPages a false ++ childPages a true

def lowMoney (a : Job) : Term := if a.ty == Z then
  (if a.i == Z then cd3 • atom 23 else 0) - cd3 • atom 25 else 0

def cherryMoney (a : Job) : Term :=
  (if paired a then (if a.ty == N then (29/1000:ℚ) else 50/1000) • atom 29 else 0) +
  (if a.ty == N && (a.i == C || a.j == C) then (9/100:ℚ) • atom 30 else 0) +
  (if paired a && a.ty == N then (15/1000:ℚ) • o + (45/1000:ℚ) • atom 31 else 0) +
  (if paired a && a.lo then (19/1000:ℚ) • atom 34 else 0)

def lack (a : Job) := if a.relay then
    ((ce+(if a.j == C then 0 else ce3))*a.share) • g else (0 : Term)

def pathPrice (a : Job) :=
  if a.split then (1/2:ℚ) • (a.rate • w+a.rate • W+lack a)
  else if a.way == 0 then a.rate • w else a.rate • W + lack a

def claim (a : Job) :=
  (if a.nearC a.way then
    (if a.adjacent then (if a.ty == Z then 2*ce else 54/100*ce) • atom 36 else 0) +
    (if a.relay then (ce*a.share) • (if a.way == 0 then G else H) else 0) +
    (if a.hi then ce • atom 38 else 0) else 0) +
  (if a.special then (23/4000:ℚ) • target a else 0) +
  (if a.newTurn then atom 42 else 0)

def childCost (a : Job) (rgt : Bool) : Term :=
  if arm a rgt == C then cherryP (foot rgt) (rem rgt) else act rgt

def doubleCost (a : Job) :=
  basic a + lowMoney a + cherryMoney a + (if a.third then take a else 0)
  - pathPrice a + claim a + childCost a false + childCost a true - cF • y

def page (a : Job) := if a.unary then unary a else twins a
def bill (a : Job) := if a.unary then singleCost a else doubleCost a
def condition (a : Job) := (page a).Sealed (bill a)

end DD.Tile.Signal

import DD.Tile.Place
/-!
The real inequalities underlying (22)–(27). This layer uses true minima,
maxima, costs and distances. It has no vector of unknown auxiliary signals.
Only the pulse selection has an explicit tie convention.
-/
namespace DD.Tile
open Kind
noncomputable section

def ask (i : Kind) (num strip : ℕ) (t r q : ℝ) :=
  if i == T then Price.m*t
  else if i == C then Price.m*(t+r)+Price.cherry*(t-r)
  else price (i.code num) t r + if strip < 6 then turn strip t r q else 0

namespace Job
def rootPrice (a : Job) (b : Geo) :=
  price a.key b.t b.r + if a.panel < 6 then turn a.panel b.t b.r b.q else 0

def low (a : Job) (b : Geo) := (loEdge a.digit:ℝ)*b.r
def high (a : Job) (b : Geo) := (loEdge (a.digit+1):ℝ)*b.r
def imp (a : Job) (b : Geo) := if a.pays then b.pressure else 0

def common (a : Job) (b : Geo) :=
  b.bare - (if a.unary then 0 else Price.turn*b.g) +
  (a.j.level+a.ty.level-a.i.upper:ℚ)*b.g +
  a.i.level*b.u + a.j.level*b.v - a.ty.level*b.z +
  a.factor*b.pressure - a.rootPrice b +
  (if a.hi then (9/100)*max 0 (a.low b - b.uStar) + Price.E * max 0 (b.vStar-a.high b) +
    (if a.i == C then (1/10)*max 0 (min (a.low b) (max 0 (b.u-b.z)) - max 0 (b.v-b.z)) else 0) +
    (if a.j == C then (1/10)*max 0 (min (a.low b) (max 0 (min b.x b.v-b.z)) -
      max 0 (b.u-b.z)) else 0) else 0)

def power (a : Job) (b : Geo) :=
  3/4 * (2*b.z-b.g-b.q) + if a.j == Z then 0 else b.v/2+b.g/4
def halt (b : Geo) := max (max 0 (b.x-b.W)) (min b.x b.v)
def second (a : Job) (b : Geo) :=
  if a.j == C && !a.wide && !a.mid then halt b else max 0 (b.x-b.W)
def cashed (a : Job) (b : Geo) := if a.j == C then halt b else max 0 (b.x-b.W)
def earlyEnd (a : Job) (b : Geo) := b.t - (roof a.panel:ℝ)*b.t
def lateEnd (a : Job) (b : Geo) := b.t - (Tile.low a.panel:ℝ)*b.t
def keep (b : Geo) (u : ℝ) := min u (max 0 (max u (min b.x b.H)-b.z))
def returnDue (b : Geo) (u : ℝ) := keep b u - max 0 (u-b.z)
def arrears (a : Job) (b : Geo) :=
  Price.e*min (returnDue b (a.earlyEnd b)) (returnDue b (a.lateEnd b)) +
  Price.e₃*max 0 (keep b (a.earlyEnd b)-b.W)
def shapeError (a : Job) (b : Geo) :=
  if Signal.spreadFlag a then
    (|b.x-2*b.z|+|b.g-b.z|+|b.v-b.z|+|b.q-b.z|)/3 else b.y
def innerPrice (a : Job) (b : Geo) :=
  if a.j == C then Price.m*(b.y+b.v) + Price.cherry*(b.y-b.v)
  else price a.child b.y b.v +
    if a.subpanel < 6 then turn a.subpanel b.y b.v (if a.j == Z then b.g else 0) else 0

/-- The equal-distance line permits the second debit as well. -/
def thirdFee (a : Job) (b : Geo) (direct : Bool) :=
  if direct then -(23/2000)*min (b.r/2) b.uStar + a.imp b / 3
  else -(23/4000)*b.r + a.imp b

def unaryValue (a : Job) (b : Geo) (direct : Bool) :=
  a.common b + Price.m*b.x +
  (if a.ty == Z then (Price.δ + (if a.j == C then Price.e else 0))*b.H -
    Price.δ₃*max 0 (a.power b) else
    if a.j == C then (9/100)*min b.z b.v + (19/1000)*b.v else 0) +
  (if a.third then a.thirdFee b direct else 0) +
  (if a.hi then Price.e*min ((13/20)*b.r) (a.cashed b) else 0) +
  (if a.relay then (Price.e + (if a.j == C then Price.e₃ else 0)) *
    a.share*a.second b else 0) +
  (if Signal.moneyFlag a then a.arrears b else 0) + a.innerPrice b +
  (if a.lo then Price.turn' else Price.turn) * min b.x (max 0 (b.g-2*b.z+b.q))

def pivot (a : Job) (b : Geo) :=
  if a.i == C && a.j != C then 20*(b.w-b.W)-9*b.u
  else if a.j == C && a.i != C then 20*(b.w-b.W)+b.g+9*b.v
  else 2*(b.w-b.W)-b.g

def clip (b : Geo) := min b.o (max 0 (b.x-max b.w b.W))
def tgt (a : Job) (b : Geo) := if a.i == C then b.v else b.u
def lowCharge (a : Job) (b : Geo) :=
  b.z - b.r/2 - 3*b.q/4 - b.g - (if a.i == Z then max 0 (b.u/2-b.g) else 0) -
  (if a.j == Z then b.v/2+b.g else 0)
def multiple (b : Geo) := min (min b.u b.v) (max 0 (max (b.v-b.w) (b.u-b.W)))
def singleExtra (a : Job) (b : Geo) :=
  if Signal.paired a then |min b.u b.z-min b.v b.z|
  else if a.i == C then max 0 (min b.z b.u-b.v) else max 0 (min b.z b.v-b.u)

def moveC (a : Job) (b : Geo) :=
  if a.i == C then min b.H (max 0 (b.u-b.W)) else min b.G (max 0 (b.v-b.w))
def crop (a : Job) (b : Geo) :=
  min ((13/20)*b.r) (max 0 (b.x-(if a.way == 1 then b.W else b.w)))
def pushed (kind : ℕ) (w g : ℝ) := w + if kind == 2 then g/10 else 0
def endAt (kind : ℕ) (g : ℝ) := (if kind == 0 then (3/8:ℝ) else 3/5)*g
def available (a : Job) (b : Geo) :=
  b.x - max (pushed a.left b.w b.G) (pushed a.right b.W b.H)
def area (a : Job) (b : Geo) :=
  (if a.left < 2 then max 0 (a.available b - endAt a.left b.G) else 0) +
  (if a.right < 2 then max 0 (a.available b + b.g - endAt a.right b.H) else 0)

def chargeC (a : Job) (b : Geo) :=
  (if Signal.paired a then (if a.ty == N then (29/1000:ℝ) else 50/1000)*multiple b else 0) +
  (if a.ty == N && (a.i == C || a.j == C) then 9/100*a.singleExtra b else 0) +
  (if Signal.paired a && a.ty == N then 15/1000*b.o + 45/1000*min b.o (b.u+b.v-b.k) else 0) +
  (if Signal.paired a && a.lo then 19/1000*clip b else 0)

def transitLoss (a : Job) (b : Geo) :=
  if a.relay then (Price.e + (if a.j == C then 0 else Price.e₃))*a.share*b.g else 0
def pathDebit (a : Job) (b : Geo) :=
  if a.split then (a.rate*b.w+a.rate*b.W+a.transitLoss b)/2
  else if a.way == 0 then a.rate*b.w else a.rate*b.W+a.transitLoss b

def across (a : Job) (b : Geo) :=
  (if a.nearC a.way then
    (if a.adjacent then (if a.ty == Z then 2*Price.e else 54/100*Price.e)*a.moveC b else 0) +
    (if a.relay then Price.e*a.share*(if a.way == 0 then b.G else b.H) else 0) +
    (if a.hi then Price.e*a.crop b else 0) else 0) +
  (if a.special then (23/4000)*a.tgt b else 0) +
  (if a.newTurn then min (13/2000*a.area b) (3/5*Price.E*b.o) else 0)

def Label.net (l : Label) (t r d : ℝ) := if l.ratio*d ≤ r then
  price l.onState t r - (Price.E₂*l.gain)*max 0 d else price l.off t r

def armValue (a : Job) (b : Geo) (right : Bool) :=
  let t := if right then b.y else b.x
  let r := if right then b.v else b.u
  let d := if right then b.d-b.u else b.d-b.v
  if (if right then a.j else a.i) == C then Price.m*(t+r)+Price.cherry*(t-r)
  else (a.badge right).net t r d

def dualValue (a : Job) (b : Geo) :=
  a.common b +
  (if a.ty == Z then (if a.i == Z then Price.δ₃*min b.g (b.u/2) else 0) -
    Price.δ₃*max 0 (a.lowCharge b) else 0) +
  a.chargeC b + (if a.third then -(23/4000)*b.r + a.imp b else 0) -
  a.pathDebit b + a.across b + a.armValue b false + a.armValue b true
end Job
end
end DD.Tile

import DD.Weave.Note
import DD.Weave.Relay
/-! Resources held across one cut. The first group uses only the
geometry and the threshold. The second is the actual price of future
contact and pressure requests, with their signs fixed at the sending end. -/
namespace DD.Weave
open Early KSum Twig Price Tile Tile.Kind Budget
noncomputable section

variable {V ι : Type}

def entered (r : Role) (t : BTree V) (w : ℝ) :=
  if r.hi then
    receipt t w (Tile.Job.loEdge r.digit * slack t w)
      (Tile.Job.loEdge (r.digit+1) * slack t w)
  else 0

def pulse (r : Role) (t : BTree V) (w : ℝ) :=
  (r.factor:ℝ)*spot t w +
    if r.third then
      let p := if r.pays then spot t w else 0
      if immediate t then p/3-23/2000 * min (slack t w/2) (freeFall t w)
      else p-23/4000*slack t w
    else 0

def doorstep (t : BTree V) : ℝ :=
  match info t with
  | none => 0
  | some y => max 0 (t.near-y.w)

def sendMore (r : Role) := r.lo && r.quota == 2

/-- Extra two-level money passed to the unique next node. -/
def present (t : BTree V) (w d : ℝ) : ℝ :=
  match info t with
  | none => 0
  | some y =>
    if Late.cherry y.arm then
      let p₀ := Late.near t w-d
      let K := min p₀ (max 0 (max p₀ (min t.near y.arm.near)-w))
      Price.e*(K-max 0 (p₀-w)) + Price.e₃*max 0 (K-y.w)
    else 0

def facePrice (k : Kind) (n : Note) (t : BTree V) (w : ℝ) :=
  let r := token k n
  let mt := Late.near t w
  let rest := slack t w
  if k == T then Price.m * mt
  else if k == C then Price.m*(mt+rest) + Price.cherry*(mt-rest)
  else priceAt r.key r.panel mt rest n.angle

def bulkLoss (k : Kind) (n : Note) (t : BTree V) (w L : ℝ) :=
  if k.plain then chargeAt k n * max 0 (L-Late.near t w) else 0

variable [DecidableEq V]
def held (A : World V ι) (r : Role) (t : BTree V) (w : ℝ) :=
  if r.hi then Late.request A t w
  else if r.relay then
    (r.share:ℝ)*(if r.lo then Late.bulk A t (Late.next t)
      else if r.wide || r.mid then Late.part A t 3 (doorstep t)
      else Late.bulk A t 3)
  else 0

def retained (A : World V ι) (t : BTree V) (w : ℝ) : ℝ :=
  match t with
  | .tip _ => 0
  | .fork v i a j b =>
    let c := Site.mk v i a j b w
    match info t with
    | some y => spare A c y.source y.arm y.w
    | none => if Late.cherry t then carryFee A t else 0

def pot (A : World V ι) (ξ : ℝ) (t : BTree V) (w : ℝ) :=
    mass A t ξ * (Late.near t w + slack t w) - A.extra t * slack t w / 3

def passage (A : World V ι) (k : Kind) (n : Note)
    (t : BTree V) (w L : ℝ) :=
  let r := token k n
  let d := n.angle * Late.near t w
  let income := if sendMore r then present t w d else 0
  let lowFee := if k == Z then
    massLow (A.rate t)*(slack t w/2+3*d/4) else 0
  facePrice k n t w + excess t.near w / 10 + (r.rate:ℝ)*Late.distance t
    - lowFee + retained A t w - held A r t w - pulse r t w
    - entered r t w - income - bulkLoss k n t w L

def allowance (A : World V ι) (ξ : ℝ) (t : BTree V) (w L : ℝ) (n : Note) :=
  pot A ξ t w + (if Late.inner t then passage A (tag A ξ t) n t w L else Price.m*w)

theorem tip_price (A : World V ι) (ξ : ℝ) (v : V) (w L : ℝ) (n : Note)
    (hw : 0 ≤ w) :
    allowance A ξ (.tip v) w L n = (Price.s+Price.m)*w := by
  simp [allowance,pot,Late.inner,Late.near,slack,remain,mass,BTree.near,neg_nonpos.mpr hw]
  ring

end
end DD.Weave

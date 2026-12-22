import RP.SF167.Menu
namespace R67.Price
noncomputable section

/-! All monetary quantities are normalized by the same p as the auction.
Intervals for the hinge in (40) are treated pessimistically. A zero
activation works on both branches of the single-name cap. -/

structure Action where
  v : ℚ
  t : ℚ
  durations : List (ℕ × ℕ)
  actual : Blend
  without : Blend

structure Cell where
  tariff : Base
  sale : Action
  hit : Action
  left : Action
  absentHit : Action
  absent : Action
  guard : Envelope

def Cell.read (c : Cell) : State → Action
  | .A => c.sale
  | .H => c.hit
  | .L => c.left
  | .X => c.absentHit
  | .N => c.absent

def role (k : Kind) (t : Base) (j : State) (real : Bool) : Role :=
  if k.preferred then
    if j == .A && t.send && real then .extra else .anchored
  else .ordinary

def Action.arrange (z : Action) (k : Kind) (t : Base) (j : State) (real : Bool) :=
  blend (role k t j real) (if real then z.actual else z.without)

def flexible (k : Kind) (j : State) := k == .priority && j.present
def slot (sh qa qb : Bool) := 4*sh.toNat+2*qa.toNat+qb.toNat
def Action.lengths (z : Action) (sh qa qb : Bool) : ℚ × ℚ :=
  let x := z.durations[slot sh qa qb]?.getD (0,0)
  (grid x.1,grid x.2)
def Action.range (z : Action) (k : Kind) (j : State) : Prop :=
  0 ≤ z.t ∧ z.t ≤ z.v ∧ z.v ≤ massCap ∧
  (k ≠ .priority → z.t=0) ∧
  (k = .ordinary → j = .A ∨ j = .H → floorV ≤ z.v) ∧
  (k = .alerted → z.v=floorV) ∧
  (k.variableRate = false → k ≠ .alerted → z.v=0)
instance (z : Action) (k : Kind) (j : State) : Decidable (z.range k j) := by
  unfold Action.range;infer_instance

def fee (k : Kind) (j : State) (t : Base) (s : ℚ) (qa : Bool) : ℚ :=
  if j == .A then
    if flexible k j then (if qa then 0 else Q*(1-s)) else Q*max 0 (1-s)
  else if j.hit then Q-t.D j else 0
def through (k : Kind) (j : State) (s : ℚ) (qa : Bool) : ℚ :=
  if j == .A then (if flexible k j && qa then 2*Q else Q*s) else 0
def detour (k : Kind) (j : State) (s : ℚ) (qa : Bool) : ℚ :=
  if j == .A then (if flexible k j then (if qa then Q else Q*s) else Q*min s 1) else 0
def third (k : Kind) (j : State) (s : ℚ) (qa : Bool) : ℚ :=
  if j == .A && flexible k j && !qa then Q*s else 0
def support (k : Kind) (j : State) (s f : ℚ) :=
  if flexible k j then max 0 (s-f) else 0
def alert (k : Kind) (s : ℚ) : ℚ := if k == .alerted then (s-r)*floorV else 0

def times (k : Kind) (j : State) (dx : ℚ) (sh : Bool) (l z : ℚ) :=
  0 ≤ l ∧ 0 ≤ z ∧ l ≤ β+(if sh then 0 else short) ∧
    z ≤ (if sh then short else 0) ∧ (dx=0 → l=0) ∧ (flexible k j = false → z=0)
instance (k : Kind) (j : State) (dx : ℚ) (sh : Bool) (l z : ℚ) :
    Decidable (times k j dx sh l z) := by unfold times;infer_instance

def early (k : Kind) (j : State) (t : Base) (v low high f : ℚ)
    (sh qa qb : Bool) (l z : ℚ) : Prop :=
  let dx := support k j low f
  let base := t.pay j f
  let once := if qb then 0 else (1-dx)*l
  let twice := if qb then 2*l else dx*l
  let more := if qb then 0 else dx*l
  times k j dx sh l z ∧
  fee k j t low qa + base + once + (1+f)*z ≤ (r-high)*v+alert k high ∧
  high*v+base ≤ w+through k j low qa+twice+(1-f)*z ∧
  high*v+base ≤ w+detour k j low qa+twice+2*(omega₀-short)+(1-f)*z ∧
  high*v+base+f*z ≤ w+C+third k j low qa+more
instance (k : Kind) (j : State) (t : Base) (v low high f : ℚ)
    (sh qa qb : Bool) (l z : ℚ) : Decidable (early k j t v low high f sh qa qb l z) := by
  unfold early; infer_instance

def earlyBox (W : Box) (j : State) (t : Base) (z : Action) :=
  ∀ sh ∈ [false,true], ∀ qa ∈ [false,true], ∀ qb ∈ [false,true],
  early W.kind j t z.v W.low W.high W.f1 sh qa qb
    (z.lengths sh qa qb).1 (z.lengths sh qa qb).2
instance (W : Box) (j : State) (t : Base) (z : Action) : Decidable (earlyBox W j t z) := by
  unfold earlyBox;infer_instance

def lastPay (s f v grant : ℚ) (real : Bool) (P : Plan) :=
  P.positive+R*P.y ≤ r*v ∧
  (real=true → a-f*P.c+(s-1)*P.x ≤ H s grant v) ∧
  a-f*P.c+(s-2)*P.x-P.y ≤ B s grant v
instance (s f v grant : ℚ) (real : Bool) (P : Plan) : Decidable (lastPay s f v grant real P) := by
  unfold lastPay;infer_instance

def required (k : Kind) (real : Bool) := real || k.preferred
def lastBox (W : Box) (j : State) (t : Base) (z : Action) :=
  ∀ real ∈ [true,false], required W.kind real = true →
   ∀ f ∈ [W.f0,W.f1], ∀ s ∈ [W.low,W.high],
     lastPay s f z.v (t.bonus j) real (z.arrange W.kind t j real)
instance (W : Box) (j : State) (t : Base) (z : Action) : Decidable (lastBox W j t z) := by
  unfold lastBox;infer_instance

def weakH (W : Box) (t : Base) (j : State) (v : ℚ) :=
  W.low-1+(r-W.high)*v+t.bonus j
def weakB (W : Box) (t : Base) (j : State) (v : ℚ) :=
  w+W.low-W.high*v+t.bonus j
def shareAt (h u q : ℚ) := (1-q)*h+q*u
def Four.fits (D : Four) (f h u : ℚ) :=
  D.start ≤ h ∧ D.center ≤ shareAt h u f ∧ D.kink ≤ shareAt h u ((1+f)/2) ∧ D.stop ≤ u
instance (D : Four) (f h u : ℚ) : Decidable (D.fits f h u) := by
  unfold Four.fits;infer_instance
def pureBox (W : Box) (E : Envelope) (t : Base) (j : State) (v : ℚ) :=
  let h := weakH W t j v
  let u := weakB W t j v
  2*a/3+d*(W.high-1) ≤ h ∧ 2*a/3+d*(W.high-2) ≤ u ∧
  E.normal1 ≤ h ∧ E.normal2 ≤ u ∧ E.left.fits W.f0 h u ∧ E.right.fits W.f1 h u
instance (W : Box) (E : Envelope) (t : Base) (j : State) (v : ℚ) :
    Decidable (pureBox W E t j v) := by unfold pureBox;infer_instance

end
end R67.Price

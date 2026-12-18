import RP.Relay.Clock
/-! Rational boxes for the response. All box entries are bounds in original units. -/
namespace Relay

structure Box where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  pr : Bool
  deriving Repr

def Box.legal (m : Box) : Prop :=
  0 ≤ m.a ∧ m.a ≤ m.b ∧ m.b ≤ J ∧ 0 ≤ m.c ∧ m.c ≤ m.d ∧ m.d ≤ 2 ∧
    (if m.pr then 1 ≤ m.c else m.d ≤ 1)

instance (m : Box) : Decidable m.legal := by unfold Box.legal; infer_instance

def Box.contains (m : Box) (s x : ℚ) : Prop :=
  m.a ≤ s ∧ s ≤ m.b ∧ m.c ≤ x ∧ x ≤ m.d

def exposure (s : ℚ) := min p (max 0 ((s-p-A+Q*p)/(3*h+Q)))
def expiry (x : ℚ) := 2/x-1
def Box.f (m : Box) : ℚ := if m.pr then expiry m.c else 1
def Box.el (m : Box) := exposure m.a
def Box.eu (m : Box) := exposure m.b
def Box.endE (m : Box) := if m.c = 0 then J else min J (p*expiry m.c)
def Box.money (m : Box) : ℚ := if m.pr then max 0 (m.a-p*m.f) else 0
def Box.slot (m : Box) : ℚ := Q*m.c/2
def Box.grant (m : Box) (on : Bool) (e : ℚ) : ℚ := if on then m.a-e else 0
def Box.standard (m : Box) (e : ℚ) :=
  A+3*h*m.eu + min m.d 1 * max 0 (L-h*(m.el+e))
def Box.flat (m : Box) := k-(2*A-k)*(2-m.d)/m.d

def two (u : ℚ) := μ+V*u
def three (u : ℚ) := μ₃+V₃*u
def pre (u : ℚ) := 2*μ/3+(2*V/3+h)*u

def Box.income (w : Box) (m n : ℕ) : ℚ :=
  (if 0 < m then 31/200*w.c/2 else 0) +
  (if w.pr ∧ 0 < m+n then 7/200 else 0) + (if m=2 then 17/400 else 0)

def Box.requirement (w : Box) (m n : ℕ) : ℚ :=
  let need := (m:ℚ)*two w.eu + (n:ℚ)*three w.eu
  let a := w.income m n
  max (need - w.a*max 0 (a-η))
      (need + (if m+n < 2 then pre w.eu else 0) + k*((m:ℚ)+4)/6 -
        w.a * max 0 (69/100+a-(if m < 2 then ω else 0)-η))
def Box.D (w : Box) (m : ℕ) :=
  max (w.requirement m 0)
    (max (w.requirement m (1 ⊓ (2-m))) (w.requirement m (2-m)))
def Box.bulk (w : Box) := max (two w.eu) (max (w.D 0) (max (w.D 1) (w.D 2)))

def Box.T (w : Box) (m : ℕ) :=
  (m:ℚ)*two w.eu + (3-(m:ℚ))*three w.eu
def Box.Tn (w : Box) (m : ℕ) :=
  w.T m+(if m < 3 then pre w.eu - three w.eu else 0)+k*((m:ℚ)+6)/9

inductive Method | basic | slope | flat | thin
  deriving DecidableEq,Repr
structure Reply where
  v : ℚ
  l : ℚ
  t : ℚ
  deriving Repr

def Reply.ok (q : Reply) : Prop :=
  0 ≤ q.v ∧ q.v ≤ 1 ∧ 0 ≤ q.l ∧ q.l ≤ β ∧ 0 ≤ q.t ∧ q.t ≤ q.v
instance (q : Reply) : Decidable q.ok := by unfold Reply.ok; infer_instance

def Box.sing (w : Box) (q : Reply) := w.a-p+(J-w.a)*q.v
def Box.dbl (w : Box) (q : Reply) := W+(1-q.v)*w.a
def Box.floor (w : Box) (q : Reply) := min (w.sing q) (w.dbl q)
def Box.base (w : Box) (on : Bool) (e : ℚ) (q : Reply) : Prop :=
  q.ok ∧
  (on = true → w.eu ≤ w.a-e) ∧
  Q*(p-w.el)+q.l*max 0 (p-w.money) ≤ (J-w.b)*q.v ∧
  w.b*q.v-W ≤ w.slot*w.grant on e+q.l*w.money ∧
  w.b*q.v-W ≤ 2*θ*p+w.slot*min (w.grant on e) p+q.l*min w.money p ∧
  w.standard e ≤ w.floor q ∧
  N ≤ w.sing q-ω*(w.b-p) ∧
  N ≤ w.dbl q-ω*w.b
instance (w : Box) (on : Bool) (e : ℚ) (q : Reply) : Decidable (w.base on e q) := by
  unfold Box.base
  infer_instance

def Box.growth (w : Box) (e : ℚ) (q : Reply) (x y : ℚ) : Prop :=
  y+2*h*(2-x)*w.eu-h*x*e ≤ w.floor q
def Box.onLine (w : Box) (e : ℚ) (q : Reply) (l : Segment) : Prop :=
  let a := max 1 l.a
  let c := min w.d l.c
  a ≤ c → w.growth e q a (l.atX a) ∧ w.growth e q c (l.atX c)
instance (w : Box) (e : ℚ) (q : Reply) (l : Segment) : Decidable (w.onLine e q l) := by
  unfold Box.onLine Box.growth
  dsimp only
  infer_instance

def Box.extra (w : Box) (m : Method) (e : ℚ) (q : Reply) : Bool :=
  match m with
  | .basic => !w.pr
  | .slope => segments.all fun l => decide (w.onLine e q l)
  | .flat => decide (w.flat ≤ w.floor q)
  | .thin => decide (k ≤ w.sing q ∧ k ≤ w.dbl q+ω*p)

def Box.roster (w : Box) (q : Reply) (m : ℕ) : Prop :=
  w.D m ≤ W-w.b*q.v+J*((q.v-q.t)/(5-2*(m:ℚ))+(1-w.f)*q.t)
def Box.three (w : Box) (q : Reply) (m : ℕ) : Prop :=
  let gross := W+C-w.b*q.v+J*q.v/(7-2*(m:ℚ))
  w.T m ≤ gross ∧ w.Tn m ≤ gross+w.a*(69/100-ω-η)
instance (w : Box) (q : Reply) (m : ℕ) : Decidable (w.roster q m) := by
  unfold Box.roster; infer_instance
instance (w : Box) (q : Reply) (m : ℕ) : Decidable (w.three q m) := by
  unfold Box.three; dsimp only; infer_instance

def Box.mixed (w : Box) (q : Reply) : Bool :=
  ((List.range 3).all fun m => decide (w.roster q m)) &&
  ((List.range 4).all fun m => decide (w.three q m)) &&
  decide (w.bulk ≤ W+C-w.b*q.v-J*w.f*q.t)

def Box.test (w : Box) (m : Method) (on : Bool) (e : ℚ) (q : Reply) : Bool :=
  decide (w.base on e q) && w.extra m e q && w.mixed q

def point (s x : ℚ) : Box := ⟨s,s,x,x,decide (1 < x)⟩
def enable (s e : ℚ) : Bool := decide (exposure s ≤ s-e)
def answers (s x e : ℚ) (m : Method) (q : Reply) :=
  (point s x).test m (enable s e) e q
end Relay


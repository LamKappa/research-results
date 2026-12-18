import RP.Receipt.Constants
namespace Rates

inductive State | openQ | closed | absent
  deriving DecidableEq,Repr

structure Window where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  pr : Bool
  state : State
  deriving Repr

structure Response where
  v : ℚ
  l : ℚ
  t : ℚ
  deriving Repr

def point (s f : ℚ) (pr : Bool) (state : State) : Window := ⟨s,s,f,f,pr,state⟩
def Window.inBox (w : Window) (s f : ℚ) : Prop :=
    w.a ≤ s ∧ s ≤ w.b ∧ w.c ≤ f ∧ f ≤ w.d

def Window.D (w : Window) := if w.state=.openQ then 0 else offer w.b
def Window.e (w : Window) (x : ℚ) := match w.state with
  | .openQ => x*scaleFloor w.a w.b
  | .closed => scaleFloor w.a w.b
  | .absent => 0
def Window.g (w : Window) (x : ℚ) :=
  if w.state=.openQ then (1-x)*w.a+x*u w.a else 0
def Window.credit (w : Window) (x : ℚ) :=
  if w.state=.openQ then w.g x else offer w.a
def Window.money (w : Window) :=
  if w.pr then max 0 (w.a-p*w.d) else 0

def Window.range (w : Window) (q : Response) : Prop :=
  0 ≤ q.v ∧ q.v ≤ 1 ∧ 0 ≤ q.l ∧ q.l ≤ β ∧ 0 ≤ q.t ∧ q.t ≤ q.v ∧
  (w.pr=false → q.t=0 ∧ q.l=0) ∧ (w.state=.absent → q.l=0)
instance (w : Window) (q : Response) : Decidable (w.range q) := by
  unfold Window.range; infer_instance

def Window.cash (w : Window) (x : ℚ) (q : Response) : Prop :=
    Q*max 0 (p-w.credit x)+q.l*max 0 (p-w.money) ≤ (J-w.b)*q.v ∧
    w.b*q.v-W ≤ Q*w.g x+q.l*w.money ∧
    w.b*q.v-W ≤ 2*p*θ+Q*min p (w.g x)+q.l*min p w.money
instance (w : Window) (x : ℚ) (q : Response) : Decidable (w.cash x q) := by
  unfold Window.cash; infer_instance

def Window.H (w : Window) (q : Response) := w.a-p+(J-w.a)*q.v
def Window.B (w : Window) (q : Response) := W+(1-q.v)*w.a
def Window.I (w : Window) (q : Response) := min (w.H q) (w.B q)
def Window.I' (w : Window) (q : Response) :=
  min (w.H q-ω*(w.b-p)) (w.B q-ω*w.b)
def Window.pays (w : Window) (x : ℚ) (q : Response) (t : Plan) : Prop :=
   (k+t.c)/2+(3*t.a+t.b)*w.D-t.a*w.e x ≤ w.I q ∧
    2*(k+t.c)/5+(4*t.a+t.b)*w.D ≤ w.I q
instance (w : Window) (x : ℚ) (q : Response) (t : Plan) : Decidable (w.pays x q t) := by
  unfold Window.pays; infer_instance
def Window.common (w : Window) (x : ℚ) (q : Response) : Prop :=
   k/3+U w.D ≤ w.I q ∧ k/2+P w.D ≤ w.I q ∧
   2*k/3+2*h*w.D-h*w.e x ≤ w.I q ∧
   ∀ t ∈ plans,w.pays x q t
instance (w : Window) (x : ℚ) (q : Response) : Decidable (w.common x q) := by
  unfold Window.common; infer_instance

def Window.thin (w : Window) (x : ℚ) := N+3*γ*w.D-γ*w.e x
def Window.wide (w : Window) := N₅+4*γ*w.D
def Window.line (w : Window) (x f : ℚ) := f*w.thin x+(1-f)*w.wide
def Window.early (w : Window) (x : ℚ) (q : Response) : Prop :=
    w.wide ≤ w.I' q ∧ (if w.pr then
        w.line x w.c ≤ w.I' q ∧ w.line x w.d ≤ w.I' q
       else w.thin x ≤ w.I' q ∧ k/3+ω*p+4*γ*w.D ≤ w.I' q)
instance (w : Window) (x : ℚ) (q : Response) : Decidable (w.early x q) := by
  unfold Window.early; infer_instance

def Window.clock (w : Window) (x : ℚ) (q : Response) : Option Plan → Prop
  | none => w.pr = true ∧ w.D = 0 ∧ k ≤ w.H q ∧ k ≤ w.B q+ω*p
  | some t => k-w.c*t.c+4*t.a*w.D-t.b*w.e x ≤ w.I q
instance (w : Window) (x : ℚ) (q : Response) (o : Option Plan) :
    Decidable (w.clock x q o) := by
  cases o <;> unfold Window.clock <;> infer_instance

def Window.pure (w : Window) (x : ℚ) (q : Response) (o : Option Plan) : Prop :=
  w.state ≠ .absent → w.common x q ∧ w.early x q ∧ w.clock x q o
instance (w : Window) (x : ℚ) (q : Response) (o : Option Plan) : Decidable (w.pure x q o) := by
  unfold Window.pure; infer_instance

end Rates

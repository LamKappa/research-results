import RP.SF167.Constants
/-! Price parameters in cost units. Only Base, the permission bit, and
the response v are read by the pricing program. Other fields are witnesses. -/
namespace R67.Price
open Finset
noncomputable section

def grid (a : ℕ) : ℚ := (a:ℚ)/100000000000
def a := activityRate
def w := grid 38508874758
def C := grid 138508874758
def K := grid 23436509540
def omega₀ := grid 31084049181
def b₃ := grid 33942244036
def b := grid 66056755964
def d := grid 26372229184
def Q := grid 44009060577
def short := grid 17686631364
def β := grid 24906890242
def μ := grid 16000000000
def floorV := grid 4200000000
def slope := grid 145100000000
def R := quoteCap

theorem constants :
    C = w+1 ∧ w ≤ 2*u/p-2 ∧ C ≥ 1 ∧ 2*omega₀ ≤ C ∧
    Q+omega₀+β=1 ∧ 0 < Q ∧ 0 < omega₀ ∧ 0 < β ∧
    b₃+b+1/100000=1 ∧ 0 < b₃ ∧ omega₀ < b ∧ 0 < d ∧ d ≤ omega₀ ∧
    0 < short ∧ short ≤ omega₀ ∧ 0 < slope ∧ slope ≤ 2 ∧ 0 < floorV ∧
    0 < μ ∧ R=r+μ ∧ p*R<1 ∧ R<2 ∧
    0 < K ∧ 2*K<a ∧ a < r-1 ∧ p*a=k := by
  norm_num [C,w,u,p,omega₀,Q,β,b₃,b,d,short,slope,floorV,μ,R,r,quoteCap,K,a,activityRate,k,grid]

inductive Kind
  | ordinary | priority | alerted | capOrd | capPri | quiet
  deriving DecidableEq, Repr
inductive State
  | A | H | L | X | N
  deriving DecidableEq, Repr
inductive Role
  | ordinary | anchored | extra
  deriving DecidableEq, Repr

def Kind.preferred (q : Kind) := q == .priority || q == .capPri
def Kind.variableRate (q : Kind) := q == .ordinary || q == .priority
def Kind.frozen (q : Kind) := q == .capPri || q == .capOrd
def State.present (j : State) := j == .A || j == .H || j == .L
def State.hit (j : State) := j == .H || j == .X
def State.debit (j : State) := j == .L || j == .N
def states (q : Kind) : List State :=
  if q == .alerted then [.A,.H] else [.A,.H,.L,.X,.N]

structure Plan where
  c : ℚ
  x : ℚ
  y : ℚ
  z : ℚ
  U : ℚ
  positive : ℚ
  deriving DecidableEq
def plan (cp cn x y z v : ℕ) : Plan :=
  ⟨grid cp-grid cn,grid x,grid y,grid z,grid v,grid cp⟩
def zero : Plan := ⟨0,0,0,0,0,0⟩

def Plan.shape (P : Plan) (t : Role) :=
  -a ≤ 2*P.c ∧ P.c ≤ K ∧ 0 ≤ P.x ∧ 0 ≤ P.y ∧ 0 ≤ P.z ∧ 0 ≤ P.U ∧
  P.x+P.y ≤ omega₀ ∧ P.z ≤ P.y ∧ P.z+short ≤ omega₀ ∧ P.z ≤ r*floorV ∧
  10*P.U ≤ a+P.c ∧ 6*P.U ≤ a-P.c ∧ 8*P.U ≤ a+2*P.c ∧
  P.c ≤ P.positive ∧ 0 ≤ P.positive ∧ P.positive ≤ K ∧
  (t = .ordinary → 0 ≤ P.c ∧ P.y = 0) ∧
  (t ≠ .extra → P.z = 0 ∧ P.U = 0)
instance (P : Plan) (t : Role) : Decidable (P.shape t) := by unfold Plan.shape;infer_instance

structure Box where
  kind : Kind
  low : ℚ
  high : ℚ
  f0 : ℚ
  f1 : ℚ
  deriving DecidableEq
def Box.In (W : Box) (s f : ℚ) := W.low ≤ s ∧ s ≤ W.high ∧ W.f0 ≤ f ∧ f ≤ W.f1
def Box.ordered (W : Box) := 0 ≤ W.low ∧ W.low ≤ W.high ∧ W.high ≤ R ∧
  0 ≤ W.f0 ∧ W.f0 ≤ W.f1 ∧ W.f1 ≤ 1
instance (W : Box) : Decidable W.ordered := by unfold Box.ordered;infer_instance

def root : Kind → Box
 | .ordinary => ⟨.ordinary,0,r,1,1⟩
 | .priority => ⟨.priority,0,r,0,1⟩
 | .alerted => ⟨.alerted,r,R,1,1⟩
 | .capOrd => ⟨.capOrd,R,R,1,1⟩
 | .capPri => ⟨.capPri,r,r,0,1⟩
 | .quiet => ⟨.quiet,r,R,1,1⟩

structure Base where
  g : ℚ
  tax : ℚ
  missing : ℚ
  send : Bool

def Base.valid (u : Base) (q : Kind) :=
  0 ≤ u.g ∧ u.g ≤ 2 ∧ 0 ≤ u.tax ∧ u.tax ≤ 2 ∧ 0 ≤ u.missing ∧ u.missing ≤ 2 ∧
  (u.send = true → q = .priority) ∧
  (q.variableRate = false → u.g=0 ∧ u.tax=Q ∧ u.missing=Q)
instance (u : Base) (q : Kind) : Decidable (u.valid q) := by unfold Base.valid;infer_instance

def Base.D (u : Base) (j : State) := if j.present then u.tax else u.missing
def Base.loan (u : Base) (j : State) := if j.debit then slope*u.D j else 0
def Base.bonus (u : Base) (j : State) :=
  match j with
  | .H => slope*(u.g+u.tax)
  | .L => slope*u.g
  | _ => 0
def Base.charge (u : Base) (j : State) (f : ℚ) :=
  if j == .A && u.send then μ*floorV*f else 0
def Base.pay (u : Base) (j : State) (f : ℚ) :=
  (if j == .A then u.g else 0)+u.charge j f
def Base.grant (u : Base) (j : State) (f : ℚ) :=
  (if j == .A then u.g+u.tax else 0)+u.charge j f

def H (s b v : ℚ) := s-1+(r-s)*v+b
def B (s b v : ℚ) := w+s*(1-v)+b
def X (s f v t : ℚ) := w-s*v+r*((v-t)/3+t*(1-f))
def Z (s f v t : ℚ) := w+C-s*v-r*f*t

end
end R67.Price

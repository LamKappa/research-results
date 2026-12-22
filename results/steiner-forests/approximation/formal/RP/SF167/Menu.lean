import RP.SF167.Vertices

namespace R67.Price
noncomputable section
def mix (t x y : ℚ) := t*x+(1-t)*y
def combine (t : ℚ) (P Q : Plan) : Plan :=
  ⟨mix t P.c Q.c,mix t P.x Q.x,mix t P.y Q.y,mix t P.z Q.z,
    mix t P.U Q.U,mix t P.positive Q.positive⟩
inductive Permits (k : Role) : Plan → Prop
  | atom {P} : P ∈ vertices k → Permits k P
  | blend {P S t} : Permits k P → Permits k S → 0 ≤ t → t ≤ 1 → Permits k (combine t P S)

def ratio (m n : ℕ) := (m:ℚ)/(m+n:ℕ)
theorem ratio_ok (m n : ℕ) : 0 ≤ ratio m n ∧ ratio m n ≤ 1 := by
  constructor
  · unfold ratio; positivity
  by_cases h : m+n=0
  · simp [ratio,h]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : (0:ℚ) < (m+n:ℕ))).mpr
    (by exact_mod_cast Nat.le_add_right m n)

abbrev Blend := List (ℕ × ℕ × ℕ)
def blend (t : Role) : Blend → Plan
  | [] => zero
  | (i,m,n)::ls => combine (ratio m n) (pick t i) (blend t ls)

theorem blend_ok (t : Role) (ls : Blend) : Permits t (blend t ls) := by
  induction ls with
  | nil =>
    apply Permits.atom
    change zero ∈ vertices t
    cases t <;> decide +kernel
  | cons q ls ih =>
    rcases q with ⟨i,m,n⟩
    exact .blend (.atom (pick_ok t i)) ih (ratio_ok m n).1 (ratio_ok m n).2

def affected (k : Kind) (f q : ℚ) := if k == .capOrd then 1 else 2*min q f-f
def hinge (f q : ℚ) := max 0 (2*q-1-f)/2
def due (s f q : ℚ) (k : Kind) (extra : Bool) (P : Plan) :=
  a*(1+f)/4 + P.c/2 + (s-1-q)*P.x +
    (s-1/2-hinge f q)*(P.y-P.z) + (if extra then s*P.z + P.U*affected k f q else 0)
def ordinaryDue (s f j : ℚ) (P : Plan) := (a+f*P.c)/2+(s-j)*P.x
def earlyLoss (s : ℚ) (P : Plan) := 2*(P.positive-K)/3+(s-1)*P.x+s*P.y
def finalLoss (s q : ℚ) (pr : Bool) (P : Plan) :=
  (1-q)*(P.positive-K+(if pr then 0 else s*P.y))+(s-1)*P.x

structure Four where
  start : ℚ
  center : ℚ
  kink : ℚ
  stop : ℚ

structure Envelope where
  normal1 : ℚ
  normal2 : ℚ
  left : Four
  right : Four
  premature : ℚ
  none : ℚ
  half : ℚ
  full : ℚ

def Envelope.side (E : Envelope) (q2 : ℕ) :=
  if q2=2 then E.full else if q2=1 then E.half else E.none
def duo (W : Box) (f q : ℚ) (P : Plan) (z : ℚ) :=
  due W.high f q W.kind false P ≤ z ∧ due W.high f q W.kind true P ≤ z
instance (W : Box) (f q : ℚ) (P : Plan) (z : ℚ) : Decidable (duo W f q P z) := by
  unfold duo;infer_instance
def probes (W : Box) (f : ℚ) (P : Plan) (D : Four) :=
  duo W f 0 P D.start ∧ duo W f f P D.center ∧
  duo W f ((1+f)/2) P D.kink ∧ duo W f 1 P D.stop
instance (W : Box) (f : ℚ) (P : Plan) (D : Four) : Decidable (probes W f P D) := by
  unfold probes;infer_instance

def losses (W : Box) (E : Envelope) (P : Plan) :=
  earlyLoss W.high P ≤ E.premature ∧ finalLoss W.high 0 W.kind.preferred P ≤ E.none ∧
  finalLoss W.high (1/2) W.kind.preferred P ≤ E.half ∧ finalLoss W.high 1 W.kind.preferred P ≤ E.full
instance (W : Box) (E : Envelope) (P : Plan) : Decidable (losses W E P) := by
  unfold losses; infer_instance

def tested (W : Box) (E : Envelope) (t : Role) (P : Plan) : Prop :=
  losses W E P ∧
  (if t = .ordinary then ordinaryDue W.high W.f1 1 P ≤ E.normal1 ∧
                           ordinaryDue W.high W.f1 2 P ≤ E.normal2
   else probes W W.f0 P E.left ∧ probes W W.f1 P E.right)
instance (W : Box) (E : Envelope) (t : Role) (P : Plan) : Decidable (tested W E t P) := by
  unfold tested; infer_instance
def stored (W : Box) (E : Envelope) : Bool :=
  [Role.ordinary,.anchored,.extra].all fun t =>
    (vertices t).all fun P => decide (tested W E t P)
end
end R67.Price

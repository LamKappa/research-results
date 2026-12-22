import RP.SF167.Conditions

namespace R67.Price
noncomputable section

/-- (number with two positions, counted final pairs, counted early owner). -/
abbrev Two := ℕ × ℕ × ℕ
def pairs : List Two :=
  [(0,0,0),(0,0,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1),(2,0,0),(2,1,0),(2,2,0)]
def doubleShare (j : ℕ) (many : Bool) := if many || j==0 then 0 else if j==1 then 2 else 1
def credit (pr : Bool) (m e : ℕ) :=
  if e==1 || m==2 || (m==1 && pr) then b₃ else 0

def liability (l h : ℚ) (pr : Bool) (m j e : ℕ) (many : Bool) (earlyBound finalBound : ℚ) :=
  let free := 2-j-e
  let q := (doubleShare j many : ℚ)/2
  let D := max 0 (max (if 0 < free then h*d else 0)
    (max (if 0 < e then earlyBound else 0) (if 0 < j then finalBound else 0)))
  (-credit pr m e*l)-free*d+j*(1-q)*K+
    max 0 (a*(m+4)/6+2*e*K/3-b*l+D)

def uniformPair (W : Box) (E : Envelope) (t : Base) (j : State) (z : Action)
    (i : Two) (many : Bool) :=
  let V := if many then Z W.high W.f1 z.v z.t else X W.high W.f1 z.v z.t
  t.loan j + liability W.low W.high W.kind.preferred i.1 i.2.1 i.2.2 many
    E.premature (E.side (doubleShare i.2.1 many)) ≤ V
instance (W : Box) (E : Envelope) (t : Base) (j : State) (z : Action) (i : Two) (many : Bool) :
    Decidable (uniformPair W E t j z i many) := by unfold uniformPair;infer_instance

def missingRelief (s f : ℚ) (pr : Bool) :=
  if pr then min (1-Q) ((1-omega₀)*max 0 (s-R*f)) else 0

def pairBox (W : Box) (E : Envelope) (t : Base) (j : State) (z : Action) :=
  (∀ i ∈ pairs, uniformPair W E t j z i false ∧ uniformPair W E t j z i true) ∧
  t.loan j+t.grant j W.f1-(1-Q) ≤ X W.high W.f1 z.v z.t ∧
  t.loan j+t.grant j W.f1+K-missingRelief W.low W.f1 W.kind.preferred ≤ Z W.high W.f1 z.v z.t
instance (W : Box) (E : Envelope) (t : Base) (j : State) (z : Action) :
    Decidable (pairBox W E t j z) := by unfold pairBox;infer_instance

def threeCost (l : ℚ) (m : ℕ) :=
  m*K/3 + max (-d*(↑(2-m):ℚ))
    (a*(m+6)/9+(if m < 3 then 2*K/3 else 0)-(b-omega₀)*l)
def threeBox (W : Box) (t : Base) (j : State) (v : ℚ) :=
  let V := w+C+(r/3-W.high)*v
  (∀ m ∈ [0,1,2,3], t.loan j+threeCost W.low m ≤ V) ∧
    ∀ m ∈ [0,1,2], t.loan j+t.grant j W.f1+(m:ℕ)*K/3-(1-Q) ≤ V
instance (W : Box) (t : Base) (j : State) (v : ℚ) :
    Decidable (threeBox W t j v) := by unfold threeBox;infer_instance

def large (l h f : ℚ) (t : Base) (j : State) (v edges n ρ : ℚ) :=
  t.loan j+n*K+max 0 (a-(b-omega₀)*l) ≤ w+(edges-2)*C+(ρ-h)*v ∧
  t.loan j+t.grant j f+(n-1)*K ≤ w+(edges-2)*C-h*v
instance (l h f : ℚ) (t : Base) (j : State) (v e n ρ : ℚ) :
    Decidable (large l h f t j v e n ρ) := by unfold large;infer_instance
def largeBox (W : Box) (t : Base) (j : State) (v : ℚ) :=
  large W.low W.high W.f1 t j v 4 3 0 ∧
  large W.low W.high W.f1 t j v 4 4 (r/3) ∧
  large W.low W.high W.f1 t j v 5 5 0
instance (W : Box) (t : Base) (j : State) (v : ℚ) :
    Decidable (largeBox W t j v) := by unfold largeBox;infer_instance

def validState (W : Box) (E : Envelope) (t : Base) (j : State) (z : Action) :=
  z.range W.kind j ∧ earlyBox W j t z ∧
  (j.present=true → lastBox W j t z ∧ pureBox W E t j z.v) ∧
  pairBox W E t j z ∧ threeBox W t j z.v ∧ largeBox W t j z.v
instance (W : Box) (E : Envelope) (t : Base) (j : State) (z : Action) :
    Decidable (validState W E t j z) := by unfold validState;infer_instance

def validCell (W : Box) (c : Cell) :=
  W.ordered ∧ c.tariff.valid W.kind ∧
  ∀ j ∈ states W.kind, validState W c.guard c.tariff j (c.read j)
instance (W : Box) (c : Cell) : Decidable (validCell W c) := by unfold validCell;infer_instance

def check (W : Box) (c : Cell) := stored W c.guard && decide (validCell W c)

end
end R67.Price

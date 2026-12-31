import RP.SF165.Core.Params
import RP.SF165.Rate.Geometry

/-! Public prices. Only the action index is saturated. A missing row still has
all three monetary promises even when its genuine sending permission is false. -/
namespace R65.Rate
open Cfg

def grid (n : ℕ) : ℚ := (n:ℚ)/scale

inductive Kind
  | ordinary | priority | high | capOrd | highPri | capPri
  deriving DecidableEq, Repr

def Kind.pr (k : Kind) := k == .priority || k == .highPri || k == .capPri
def Kind.low (k : Kind) := k == .ordinary || k == .priority
def Kind.cap (k : Kind) := k == .capOrd || k == .capPri
def Kind.lo (k : Kind) : ℚ := if k.low then 0 else if k.cap then R else r
def Kind.hi (k : Kind) : ℚ := if k.low then r else R

def Valid (k : Kind) (s f : ℚ) : Prop :=
  k.lo ≤ s ∧ s ≤ k.hi ∧ 0 ≤ f ∧ f ≤ 1 ∧ (k.pr = false → f = 1)
instance (k : Kind) (s f : ℚ) : Decidable (Valid k s f) := by unfold Valid; infer_instance

def classify (pr : Bool) (s : ℚ) : Kind :=
  if s < r then (if pr then .priority else .ordinary)
  else if s < R then (if pr then .highPri else .high)
  else if pr then .capPri else .capOrd

theorem classify_ok {pr : Bool} {s f : ℚ} (h : 0 ≤ s) (h' : s ≤ R) (hf : 0 ≤ f)
    (hf' : f ≤ 1) (h₁ : pr = false → f = 1) :
    Valid (classify pr s) s f ∧ (classify pr s).pr = pr := by
  cases pr <;> unfold classify <;> split_ifs <;>
    simp [Valid,Kind.lo,Kind.hi,Kind.low,Kind.cap,Kind.pr,hf,hf',h₁] <;>
    repeat' first | contradiction | constructor | assumption | linarith

theorem Valid.bounds {k : Kind} {s f : ℚ} (h : Valid k s f) :
    0 ≤ s ∧ s ≤ R ∧ 0 ≤ f ∧ f ≤ 1 := by
  have hw : 0 ≤ k.lo ∧ k.hi ≤ R := by cases k <;> decide +kernel
  exact ⟨hw.1.trans h.1,h.2.1.trans hw.2,h.2.2.1,h.2.2.2.1⟩

inductive Role
  | ordinary | anchored | upgrade
  deriving DecidableEq, Repr

structure Plan where
  c : ℚ
  x : ℚ
  y : ℚ
  z : ℚ
  L : ℚ
  D : ℚ
  J : ℚ
  lam : ℚ
  U : ℚ
  ell : ℚ
  rho : ℚ
  g1 : ℚ
  g2 : ℚ
  far : ℚ
  deriving DecidableEq

structure Signal where
  sendB : Bool
  notify : Bool
  send : Bool
  allow : ℚ
  hazard : ℚ

def Signal.eligible (g : Signal) (k : Kind) :=
  k.low || (k == .high && g.notify)
def Signal.role (g : Signal) (k : Kind) (actual : Bool) : Role :=
  if k.pr then
    if k == .priority && g.send && actual then .upgrade else .anchored
  else .ordinary

structure Branch where
  timing : Bool
  mode : Fin 3
  second : Bool
  deriving DecidableEq

structure Lengths where
  alt : ℚ
  st : ℚ
  on : ℚ
  lift : ℚ

structure Body where
  v : ℚ
  vt : ℚ
  K : ℚ
  D : ℚ
  N : ℚ
  time : Branch → Lengths
  plan : Bool → Plan

structure Action extends Signal, Body
abbrev Index := Fin 10

def coord (j : Index) : ℕ × ℕ :=
  match j.val with
  | 0 => (0,0) | 1 => (0,1) | 2 => (0,2) | 3 => (0,3)
  | 4 => (1,1) | 5 => (1,2) | 6 => (1,3)
  | 7 => (2,2) | 8 => (2,3) | _ => (3,3)

def index (i j : ℕ) : Index :=
  ⟨(if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 5 else 6) + min 3 j,
    by split_ifs <;> omega⟩

def knot : ℕ → ℚ
  | 0 => 0
  | 1 => 22/100
  | 2 => 39/100
  | 3 => 475/1000
  | _ => 1

def fee : ℕ → ℚ
  | 0 => 0
  | 1 => grid 29035819055692
  | 2 => grid 93138480538813
  | _ => Q

def bit (b : Bool) : ℚ := if b then 1 else 0

def signal (miss : Bool) (j : Index) : Signal :=
  let (i,k) := coord j
  ⟨i != 0, k != 0, !miss && i != 0, if miss then 0 else fee i, fee k⟩

def segment (x : ℚ) : ℕ :=
  if x ≤ knot 1 then 0 else if x ≤ knot 2 then 1 else if x ≤ knot 3 then 2 else 3
def fraction (x : ℚ) : ℚ :=
  (x - knot (segment x)) / (knot (segment x + 1) - knot (segment x))
def interpolate (h : ℕ → ℚ) (x : ℚ) : ℚ :=
  h (segment x) + fraction x * (h (segment x + 1) - h (segment x))
def offer (x : ℚ) := interpolate fee x
def ramp (x : ℚ) := interpolate (fun i => bit (i != 0)) x

abbrev Coord := ℕ × ℕ
def posteriorTri (i j : ℕ) (upper : Bool) : Three Coord :=
  tri (i,j) (if upper then (i,j+1) else (i+1,j)) (i+1,j+1)

def postTri (p q : ℚ) :=
  posteriorTri (segment p) (segment q) (decide (fraction p ≤ fraction q))
def postW (p q : ℚ) := unitW (fraction p) (fraction q)
def postIndex (p q : ℚ) (i : Fin 3) := index (postTri p q i).1 (postTri p q i).2

/-- A strategy on ten local actions. It works for every price and either availability flag. -/
def prob (p q : ℚ) (j : Index) : ℚ :=
  (postW p q).avg (fun i => if postIndex p q i = j then 1 else 0)

def vote (p q : ℚ) (b : Body) := p*b.K + (1-q)*b.D + (q-p)*b.N
def voteAt (v : Coord) (b : Body) := vote (knot v.1) (knot v.2) b

def Action.bounds (z : Action) (k : Kind) (miss : Bool) : Prop :=
  0 ≤ z.vt ∧ z.vt ≤ z.v ∧ z.v ≤ vmax ∧
  (k.cap = true → z.v = 0) ∧ (k ≠ .priority → z.vt = 0) ∧
  (miss = false → z.toSignal.eligible k = true → floorv ≤ z.v) ∧
  -5 ≤ z.K ∧ z.K ≤ 5 ∧ -5 ≤ z.D ∧ z.D ≤ 5 ∧ -5 ≤ z.N ∧ z.N ≤ 5
instance (z : Action) (k : Kind) (miss : Bool) : Decidable (z.bounds k miss) := by
  unfold Action.bounds; infer_instance

def row (miss : Bool) (B : Index → Body) (j : Index) : Action := ⟨signal miss j,B j⟩

def Crossed (B : Index → Body) (v u : Coord) :=
  2*(-σ) ≤ voteAt v (B (index u.1 u.2)) + voteAt u (B (index v.1 v.2))
instance (B : Index → Body) (v u : Coord) : Decidable (Crossed B v u) := by
  unfold Crossed; infer_instance

def postPairs : List (Coord × Coord) :=
  [((0,0),(0,0)),((0,0),(0,1)),((0,0),(1,1)),((0,1),(0,1)),
   ((0,1),(0,2)),((0,1),(1,1)),((0,1),(1,2)),((0,2),(0,2)),
   ((0,2),(0,3)),((0,2),(1,2)),((0,2),(1,3)),((0,3),(0,3)),
   ((0,3),(0,4)),((0,3),(1,3)),((0,3),(1,4)),((0,4),(0,4)),
   ((0,4),(1,4)),((1,1),(1,1)),((1,1),(1,2)),((1,1),(2,2)),
   ((1,2),(1,2)),((1,2),(1,3)),((1,2),(2,2)),((1,2),(2,3)),
   ((1,3),(1,3)),((1,3),(1,4)),((1,3),(2,3)),((1,3),(2,4)),
   ((1,4),(1,4)),((1,4),(2,4)),((2,2),(2,2)),((2,2),(2,3)),
   ((2,2),(3,3)),((2,3),(2,3)),((2,3),(2,4)),((2,3),(3,3)),
   ((2,3),(3,4)),((2,4),(2,4)),((2,4),(3,4)),((3,3),(3,3)),
   ((3,3),(3,4)),((3,3),(4,4)),((3,4),(3,4)),((3,4),(4,4)),
   ((4,4),(4,4))]

def Votes (B : Index → Body) := ∀ ij ∈ postPairs, Crossed B ij.1 ij.2
instance (B : Index → Body) : Decidable (Votes B) := by unfold Votes; infer_instance

/-- Posterior interface. The local physical constraints on each action
are stated separately by `Paid` and proved for the very same profile. -/
structure Profile (k : Kind) (s f : ℚ) (miss : Bool) where
  body : Index → Body
  valid : Valid k s f
  bounded : ∀ j, (row miss body j).bounds k miss
  votes : Votes body

def Profile.act {k : Kind} {s f : ℚ} {miss : Bool}
    (P : Profile k s f miss) := row miss P.body

end R65.Rate

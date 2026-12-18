import RP.Receipt.Windows
namespace Rates

def income (pr : Bool) (m n : ℕ) :=
  (if pr=true ∧ 0<m+n then b₂/2 else 0) +
  (if m=2 ∨ (m=1 ∧ pr=true) then b₃ else 0) +
  (if m+n=2 then b₄/2^(2-m) else 0)
def due (m : ℕ) := k*((m:ℚ)+4)/6
def share (pr : Bool) (m n : ℕ) :=
  if pr=false ∧ 0<m+n then (1:ℚ) else rho 5 m

namespace Window
def ordinary (w : Window) (m n : ℕ) := (m:ℚ)*M w.D + n*P w.D
def first (w : Window) (m n : ℕ) :=
  w.ordinary m n - gain w.a (income w.pr m n)
def second (w : Window) (m n : ℕ) :=
  w.ordinary m n + due m + (if m+n<2 then U w.D else 0) -
    gain w.a (income w.pr m n + b₀)
def third (w : Window) (m n : ℕ) :=
  w.ordinary m n + due m + R w.D - gain w.a (income w.pr m n + b₀ - ω)
def ask (w : Window) (m n : ℕ) :=
  let a := max (w.first m n) (w.second m n)
  if m+n<2 then max a (w.third m n)
  else if m+n=2 ∧ 0<m ∧ w.pr=false then
    max a (w.ordinary (m-1) n + due m + R w.D - gain w.a (income w.pr m n+b₀-ω))
  else a
def weak (w : Window) (m : ℕ) :=
  let a := max 0 (due m+(if m=1 then U w.D else 0)-gain w.a b₀)
  if m=1 then max a (due m+R w.D-gain w.a (b₀-ω)) else a

def paysTwo (w : Window) (q : Response) (b : ℚ) :=
  W-w.b*q.v+J*((q.v-q.t)*b+q.t*(1-w.d))
def back (w : Window) (q : Response) := W+C-w.b*q.v-J*w.d*q.t

def large (w : Window) (m : ℕ) :=
  (m:ℚ)*M w.D + (↑(3-m):ℚ)*P w.D
def shifted (w : Window) (m : ℕ) :=
  (m:ℚ)*M w.D + (if m < 3 then (↑(2-m):ℚ)*P w.D + U w.D else 0) +
  k*((m:ℚ)+6)/9-gain w.a (b₀-ω)
def paysThree (w : Window) (q : Response) (m : ℕ) :=
  W+C-w.b*q.v + J*q.v*rho 7 m

def mixed (w : Window) (q : Response) : Prop :=
   M w.D ≤ w.back q ∧
   (∀ m ∈ List.range 3,∀ n ∈ List.range (3-m),
     w.ask m n ≤ min (w.paysTwo q (share w.pr m n)) (w.back q)) ∧
   (w.pr=false → ∀ m ∈ [1,2], w.weak m ≤ min (w.paysTwo q (rho 5 m)) (w.back q)) ∧
   ∀ m ∈ List.range 4, max (w.large m) (w.shifted m) ≤ w.paysThree q m
instance (w : Window) (q : Response) : Decidable (w.mixed q) := by
  unfold mixed; infer_instance

def applies (w : Window) (x : ℚ) (q : Response) (o : Option Plan) : Prop :=
  w.range q ∧ w.cash x q ∧ w.pure x q o ∧ w.mixed q
instance (w : Window) (x : ℚ) (q : Response) (o : Option Plan) :
    Decidable (w.applies x q o) := by unfold applies; infer_instance

end Window

structure Segment where
  right : ℚ
  rule : Option Plan
  lo : Response
  hi : Response

def Segment.ok (w : Window) (a : ℚ) (t : Segment) : Bool :=
  decide (a ≤ t.right) &&
  decide (w.applies a t.lo t.rule) &&
  decide (w.applies t.right t.hi t.rule)

def series (w : Window) : ℚ → List Segment → Bool
  | a,[] => decide (1 ≤ a)
  | a,t::l => t.ok w a && series w t.right l

inductive Tree where
  | leaf (l : List Segment)
  | price (m : ℚ) (l r : Tree)
  | level (m : ℚ) (l r : Tree)

def Window.left (w : Window) (y : ℚ) := {w with b := y}
def Window.right (w : Window) (y : ℚ) := {w with a := y}
def Window.bot (w : Window) (y : ℚ) := {w with d := y}
def Window.top (w : Window) (y : ℚ) := {w with c := y}

def Tree.verify : Tree → Window → Bool
  | .leaf l, w => series w 0 l
  | .price m l r, w => l.verify (w.left m) && r.verify (w.right m)
  | .level m l r, w => l.verify (w.bot m) && r.verify (w.top m)

def topBox (pr : Bool) (st : State) : Window := ⟨0,J,if pr then 0 else 1,1,pr,st⟩
def fr (a b : ℕ) := (a:ℚ)/(b:ℚ)
def sc (i : ℕ) := (i:ℚ)/2100000000000000
end Rates

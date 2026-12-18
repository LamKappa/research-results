import RP.Tempo.Size
/-! A concrete binary tree transducer. A tip is coded by one zero bit,
and a node by a one bit followed by the two prefix codes. There are no
numeric, set, iteration-count or oracle primitives. Traversal follows
the right branch of an input and applies the same finite instruction
to every node, after reading the shorter suffix. -/
namespace Tempo.Bin
inductive Cell
  | tip
  | node (left right : Cell)
namespace Cell
def size : Cell → ℕ
 | .tip => 0
 | .node a b => 1 + size a + size b
def wire : Cell → List Bool
 | .tip => [false]
 | .node a b => true :: (wire a ++ wire b)
@[simp] theorem length (a : Cell) : a.wire.length = 2*a.size+1 := by
  induction a <;> simp [size,wire, *]; omega

theorem unambiguous {x y : Cell} {s t : List Bool}
    (h : x.wire ++ s = y.wire ++ t) : x=y ∧ s=t := by
  induction x generalizing y s t with
  | tip => cases y <;> simp_all [wire]
  | node a b ih ig =>
    cases y with
    | tip => simp [wire] at h
    | node c d =>
      simp only [wire,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
      obtain ⟨h₁,h₂⟩ := ih (y:=c) h
      obtain ⟨h₃,h₄⟩ := ig (y:=d) h₂
      subst c d s
      exact ⟨rfl,rfl⟩

theorem injective : Function.Injective wire :=
  fun _ _ he => (unambiguous (congrArg (· ++ []) he)).1

def low : Cell → Cell
  | .tip => .tip
  | .node l _ => l
def high : Cell → Cell
  | .tip => .tip
  | .node _ r => r

def yes : Cell → Bool
 | .tip => false
 | .node _ _ => true
def frame (x a b : Cell) := node x (node a b)
end Cell

open Cell
inductive Code
  | arg
  | const (v : Cell)
  | left
  | right
  | seq (f g : Code)
  | both (f g : Code)
  | branch (test yes no : Code)
  | scan (op : Code)

def fee (x y : Cell) := x.wire.length + y.wire.length + 1

abbrev Outcome := Cell × ℕ
def tick (x : Cell) (out : Outcome) : Outcome := (out.1, out.2 + fee x out.1)

def walk (step : Cell → Outcome) (x b : Cell) : Cell → Outcome
  | .tip => tick (frame x b tip) (b,0)
  | .node l t =>
    let a := walk step x b t
    let z := step (frame x l a.1)
    tick (frame x b (node l t)) (z.1,a.2+z.2)

def Code.run : Code → Cell → Outcome
  | .arg,x => tick x (x,0)
  | .const a,x => tick x (a,0)
  | .left,x => tick x (x.low,0)
  | .right,x => tick x (x.high,0)
  | .seq a b,x =>
    let r := a.run x
    let s := b.run r.1
    tick x (s.1,r.2+s.2)
  | .both a b,x =>
    let r := a.run x
    let s := b.run x
    tick x (node r.1 s.1,r.2+s.2)
  | .branch a b c,x =>
    let r := a.run x
    let s := if r.1.yes then b.run x else c.run x
    tick x (s.1,r.2+s.2)
  | .scan op,x => tick x (walk op.run x.low x.high.low x.high.high)

theorem Code.writes (c : Code) (x : Cell) : (c.run x).1.size ≤ (c.run x).2 := by
  have h (z : Outcome) : (tick x z).1.size ≤ (tick x z).2 := by
    simp only [tick,fee,length];omega
  cases c <;> rw [run] <;> exact h _

variable {I : Type}
def scale (x : I → Cell) := fun i => (x i).size
def Good (x y : I → Cell) := ∃ c : Code, (∀ i,(c.run (x i)).1=y i) ∧
    Small (scale x) (fun i => (c.run (x i)).2)
theorem Good.bound {x y : I → Cell} (h : Good x y) : Small (scale x) (scale y) := by
  obtain ⟨c,he,hc⟩ := h
  apply hc.mono
  intro i
  unfold scale
  rw [← he]
  exact c.writes _

end Tempo.Bin

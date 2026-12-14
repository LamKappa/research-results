import RealT4.Board

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Ordered RealT4.Board

variable {I J X Y : Type} [Fmt X] [Fmt Y] {C : Context I X} {D : Context J Y}
  {g : I → Grid} {a b : I → ℕ}

def Eval.clamp (x : Eval C a) (y : Eval C b) : Eval C (fun i => Board.clamp (a i) (b i)) :=
  ((x.lt y).branch x (y.sub (C.const 1))).change (fun i => by simp [Board.clamp])

def Eval.max (x : Eval C a) (y : Eval C b) : Eval C (fun i => Nat.max (a i) (b i)) :=
  ((x.lt y).branch y x).change (fun i => by
    by_cases he : a i < b i
    · simp [he,Nat.max_eq_right he.le]
    · simp [he,Nat.max_eq_left (le_of_not_gt he)])

def Eval.min (x : Eval C a) (y : Eval C b) : Eval C (fun i => Nat.min (a i) (b i)) :=
  ((x.lt y).branch x y).change (fun i => by
    by_cases he : a i < b i
    · simp [he,Nat.min_eq_left he.le]
    · simp [he,Nat.min_eq_right (le_of_not_gt he)])

def Eval.zeroItem {x : I → ℝ} (f : Eval C x) : Eval C (fun _ => Ordered.zeroItem) :=
  ((f.minus f).both (C.const 0)).change (fun _ => by simp [Ordered.zeroItem])

def Eval.access {v : I → Axis} (p : Eval C v) (s : Tiny C (fun i => (v i).1)) (x : Eval C a)
    (d : Eval C (fun _ => Ordered.zeroItem)) :
    Eval C (fun i => Board.access (v i) (a i)) :=
  p.atD s (x.clamp p.right.left) d

/-- Fast local access to already materialised blocks. -/
structure View (C : Context I X) (g : I → Grid) where
  api : Eval C.unit g
  leftWidth : Tiny C (fun i => (left (g i)).1)
  rightWidth : Tiny C (fun i => (right (g i)).1)

def Tiny.pull (q : J → I) (e : ∀ j, D.level j=C.level (q j)) (b : Tiny C a) :
    Tiny D (fun j => a (q j)) := by
  refine ⟨b.k,fun j => ?_⟩
  change a _ ≤ bill (D.level j) 0 _
  rw [e]; exact b.le _

def View.pull (v : View C g) (D : Context J Y) (q : J → I) (e : ∀ j, D.level j=C.level (q j))
    (env : Eval D.unit (fun j => C.data (q j))) : View D (fun j => g (q j)) :=
  ⟨Eval.unitUse (C:=C) v.api _ q e env,
   Tiny.pull (D:=D) (C:=C) q e v.leftWidth,Tiny.pull (D:=D) (C:=C) q e v.rightWidth⟩

def View.fast (v : View C g) : Eval C g := Eval.free (C:=C) v.api
def View.δ (v : View C g) : Eval C (fun i => tick (g i)) := v.fast.right.left
def View.d (v : View C g) : Eval C (fun i => side (g i)) := v.fast.left.right
def View.m (v : View C g) : Eval C (fun i => blocks (g i)) := v.fast.left.left

def accessOn (a : Eval C g) (r : Bool)
    (p : Tiny C (fun i => (axis (g i) r).1)) (x : Eval C b) :
    Eval C (fun i => Board.access (axis (g i) r) (b i)) := by
  cases r
  · exact a.right.right.left.access p x a.right.left.zeroItem
  · exact a.right.right.right.access p x a.right.left.zeroItem

def View.width (v : View C g) (r : Bool) : Tiny C (fun i => (axis (g i) r).1) := by
  cases r
  · exact v.leftWidth
  · exact v.rightWidth

def View.take (v : View C g) (r : Bool) (i : Eval C a) (k : Eval C b) :
    Eval C (fun j => Board.take (g j) r (a j) (b j)) :=
  accessOn v.fast r (v.width r) ((i.mul v.d).add k)

def View.localTake (v : View C g) (r : Bool) (D : Context J Y)
    (q : J → I) (e : ∀ j, D.level j=C.level (q j))
    (env : Eval D (fun j => C.data (q j)))
    {i k : J → ℕ} (ind : Eval D i) (pos : Eval D k) :
    Eval D (fun j => Board.take (g (q j)) r (i j) (k j)) := by
  let a := Eval.unitUse (C:=C) v.api D q e env
  exact accessOn a r (Tiny.pull (C:=C) (D:=D) q e (v.width r)) ((ind.mul a.left.right).add pos)

def View.gap (v : View C g) (r : Bool) {p : I → ℕ} (i : Eval C a) (k : Eval C b) (q : Eval C p) :
    Eval C (fun j => Board.gap (g j) r (a j) (b j) (p j)) :=
  (v.take r i k).left.minus (v.take r i q).left

def View.value (v : View C g) {c p : I → Pt} (b : Eval C c) (x : Eval C p) :
    Eval C (fun i => Board.value (g i) (c i) (p i)) :=
  (v.take false b.left x.left).left.plus (v.take true b.right x.right).left

def View.witness (v : View C g) {c p : I → Pt} (b : Eval C c) (x : Eval C p) :
    Eval C (fun i => Board.witness (g i) (c i) (p i)) :=
  (v.take false b.left x.left).right.both (v.take true b.right x.right).right

end RealT4.Circuit

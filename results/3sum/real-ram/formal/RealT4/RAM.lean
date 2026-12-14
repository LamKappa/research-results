import RealT4.Base

/-!
A finite straight-line language and bounded loops for additive real RAM fragments.
A value of product type is a fixed-size tuple of registers. A list is a pointer.
Every constructor of Gate is a concrete operation. Compounds are finite
syntax trees. No real-valued literal, indexing or conversion.
-/
noncomputable section
namespace RealT4.Machine

/- Immutable pointer records. An empty page is a null pointer. An update can
allocate a fresh constant-size node. The scalar payload is a fixed-size tuple. -/
inductive Tree (Y : Type) where
  | empty : Tree Y
  | tip : Y → Tree Y
  | node : Tree Y → Tree Y → Tree Y

namespace Tree
def left : Tree Y → Tree Y | .node l _ => l | _ => .empty
def right : Tree Y → Tree Y | .node _ r => r | _ => .empty
def get (t : Tree Y) (d : Y) : Y := match t with | .tip x => x | _ => d
end Tree

/-- Mathematical unfolding of the contents of an immutable record. Products,
list cells and trie nodes use bounded-arity pointers. Only atom leaves are words. -/
inductive Data where
  | nat : ℕ → Data
  | int : ℤ → Data
  | real : ℝ → Data
  | flag : Bool → Data
  | nil : Data
  | leaf : Data → Data
  | pair : Data → Data → Data

class Fmt (X : Type) where
  pack : X → Data
export Fmt (pack)

instance : Fmt ℕ := ⟨Data.nat⟩
instance : Fmt ℤ := ⟨Data.int⟩
instance : Fmt ℝ := ⟨Data.real⟩
instance : Fmt Bool := ⟨Data.flag⟩
instance [Fmt X] [Fmt Y] : Fmt (X × Y) := ⟨fun z => .pair (pack z.1) (pack z.2)⟩
def packList [Fmt Y] : List Y → Data
  | [] => .nil
  | x::xs => .pair (pack x) (packList xs)
def packTree [Fmt Y] : Tree Y → Data
  | .empty => .nil
  | .tip y => .leaf (pack y)
  | .node l r => .pair (packTree l) (packTree r)
instance [Fmt Y] : Fmt (List Y) := ⟨packList⟩
instance [Fmt Y] : Fmt (Tree Y) := ⟨packTree⟩

/-- Word gates return a short integer. The cap test is part of the execution relation. -/
inductive Arith where | add | sub | mul | div | mod
def Arith.act : Arith → ℕ → ℕ → ℕ
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .div => Nat.div
  | .mod => Nat.mod

inductive Gate : (X Y : Type) → [Fmt X] → [Fmt Y] → Type 1 where
  | arg [Fmt X] : Gate X X
  | fst [Fmt X] [Fmt Y] [Fmt Z] : Gate X (Y × Z) → Gate X Y
  | snd [Fmt X] [Fmt Y] [Fmt Z] : Gate X (Y × Z) → Gate X Z
  | pair [Fmt X] [Fmt Y] [Fmt Z] : Gate X Y → Gate X Z → Gate X (Y × Z)
  | lit [Fmt X] (n : ℕ) : Gate X ℕ
  | nat [Fmt X] (op : Arith) : Gate X ℕ → Gate X ℕ → Gate X ℕ
  | diff [Fmt X] : Gate X ℕ → Gate X ℕ → Gate X ℤ
  | mag [Fmt X] : Gate X ℤ → Gate X ℕ
  | neg [Fmt X] : Gate X ℤ → Gate X Bool
  | eqn [Fmt X] : Gate X ℕ → Gate X ℕ → Gate X Bool
  | ltn [Fmt X] : Gate X ℕ → Gate X ℕ → Gate X Bool
  | add [Fmt X] : Gate X ℝ → Gate X ℝ → Gate X ℝ
  | sub [Fmt X] : Gate X ℝ → Gate X ℝ → Gate X ℝ
  | lt [Fmt X] : Gate X ℝ → Gate X ℝ → Gate X Bool
  | branch [Fmt X] [Fmt Y] : Gate X Bool → Gate X Y → Gate X Y → Gate X Y
  | empty [Fmt X] [Fmt Y] : Gate X (Tree Y)
  | tip [Fmt X] [Fmt Y] : Gate X Y → Gate X (Tree Y)
  | node [Fmt X] [Fmt Y] : Gate X (Tree Y) → Gate X (Tree Y) → Gate X (Tree Y)
  | left [Fmt X] [Fmt Y] : Gate X (Tree Y) → Gate X (Tree Y)
  | right [Fmt X] [Fmt Y] : Gate X (Tree Y) → Gate X (Tree Y)
  | get [Fmt X] [Fmt Y] : Gate X (Tree Y) → Gate X Y → Gate X Y
  | nil [Fmt X] [Fmt Y] : Gate X (List Y)
  | cons [Fmt X] [Fmt Y] : Gate X Y → Gate X (List Y) → Gate X (List Y)
  | isNil [Fmt X] [Fmt Y] : Gate X (List Y) → Gate X Bool
  | head [Fmt X] [Fmt Y] : Gate X (List Y) → Gate X Y → Gate X Y
  | tail [Fmt X] [Fmt Y] : Gate X (List Y) → Gate X (List Y)

namespace Gate

def val {X Y : Type} [Fmt X] [Fmt Y] : Gate X Y → X → Y
  | @Gate.arg _ _, x => x
  | @Gate.fst _ _ _ _ _ _ g, x => (g.val x).1
  | @Gate.snd _ _ _ _ _ _ g, x => (g.val x).2
  | @Gate.pair _ _ _ _ _ _ g h, x => (g.val x, h.val x)
  | @Gate.lit _ _ n, _ => n
  | @Gate.nat _ _ o g h, x => o.act (g.val x) (h.val x)
  | @Gate.diff _ _ g h, x => (g.val x : ℤ) - h.val x
  | @Gate.mag _ _ g, x => (g.val x).natAbs
  | @Gate.neg _ _ g, x => decide (g.val x < 0)
  | @Gate.eqn _ _ g h, x => decide (g.val x = h.val x)
  | @Gate.ltn _ _ g h, x => decide (g.val x < h.val x)
  | @Gate.add _ _ g h, x => g.val x + h.val x
  | @Gate.sub _ _ g h, x => g.val x - h.val x
  | @Gate.lt _ _ g h, x => decide (g.val x < h.val x)
  | @Gate.branch _ _ _ _ g h k, x => if g.val x then h.val x else k.val x
  | @Gate.empty _ _ _ _, _ => .empty
  | @Gate.tip _ _ _ _ a, x => .tip (a.val x)
  | @Gate.node _ _ _ _ a b, x => .node (a.val x) (b.val x)
  | @Gate.left _ _ _ _ a, x => (a.val x).left
  | @Gate.right _ _ _ _ a, x => (a.val x).right
  | @Gate.get _ _ _ _ a b, x => (a.val x).get (b.val x)
  | @Gate.nil _ _ _ _, _ => []
  | @Gate.cons _ _ _ _ g h, x => g.val x :: h.val x
  | @Gate.isNil _ _ _ _ g, x => (g.val x).isEmpty
  | @Gate.head _ _ _ _ g d, x => (g.val x).headD (d.val x)
  | @Gate.tail _ _ _ _ g, x => (g.val x).tail

/-- Including the input and result ports and both arms is a uniform upper bound. -/
def size {X Y : Type} [Fmt X] [Fmt Y] : Gate X Y → ℕ
  | @Gate.arg _ _ | @Gate.lit _ _ _ | @Gate.nil _ _ _ _ | @Gate.empty _ _ _ _ => 1
  | @Gate.tip _ _ _ _ a | @Gate.left _ _ _ _ a | @Gate.right _ _ _ _ a | @Gate.fst _ _ _ _ _ _ a | @Gate.snd _ _ _ _ _ _ a | @Gate.mag _ _ a | @Gate.neg _ _ a | @Gate.isNil _ _ _ _ a | @Gate.tail _ _ _ _ a => a.size + 1
  | @Gate.node _ _ _ _ a b | @Gate.get _ _ _ _ a b | @Gate.pair _ _ _ _ _ _ a b | @Gate.nat _ _ _ a b | @Gate.diff _ _ a b | @Gate.eqn _ _ a b | @Gate.ltn _ _ a b
  | @Gate.add _ _ a b | @Gate.sub _ _ a b | @Gate.lt _ _ a b | @Gate.cons _ _ _ _ a b | @Gate.head _ _ _ _ a b => a.size + b.size + 1
  | @Gate.branch _ _ _ _ a b c => a.size + b.size + c.size + 1

/-- Check every newly created word. Inputs belong to the caller. Copying cannot increase
their width. Signed differences of two values in [0,M] belong to [-M,M]. -/
def safe {X Y : Type} [Fmt X] [Fmt Y] (M : ℕ) : Gate X Y → X → Prop
  | @Gate.empty _ _ _ _, _ | @Gate.arg _ _, _ | @Gate.nil _ _ _ _, _ => True
  | @Gate.lit _ _ n, _ => n ≤ M
  | @Gate.tip _ _ _ _ a, x | @Gate.left _ _ _ _ a, x | @Gate.right _ _ _ _ a, x | @Gate.fst _ _ _ _ _ _ a, x | @Gate.snd _ _ _ _ _ _ a, x | @Gate.isNil _ _ _ _ a, x | @Gate.neg _ _ a, x | @Gate.mag _ _ a, x | @Gate.tail _ _ _ _ a, x => safe M a x
  | @Gate.nat _ _ o a b, x => safe M a x ∧ safe M b x ∧ o.act (a.val x) (b.val x) ≤ M
  | @Gate.node _ _ _ _ a b, x | @Gate.get _ _ _ _ a b, x | @Gate.pair _ _ _ _ _ _ a b, x | @Gate.diff _ _ a b, x | @Gate.eqn _ _ a b, x | @Gate.ltn _ _ a b, x
  | @Gate.add _ _ a b, x | @Gate.sub _ _ a b, x | @Gate.lt _ _ a b, x | @Gate.cons _ _ _ _ a b, x | @Gate.head _ _ _ _ a b, x =>
    safe M a x ∧ safe M b x
  | @Gate.branch _ _ _ _ a b c, x => safe M a x ∧ (if a.val x then safe M b x else safe M c x)

end Gate

inductive Code : (X Y : Type) → [Fmt X] → [Fmt Y] → Type 1 where
  | gate [Fmt X] [Fmt Y] : Gate X Y → Code X Y
  | bind [Fmt X] [Fmt Y] [Fmt Z] : Code X Y → Code (X × Y) Z → Code X Z
  | seq [Fmt X] [Fmt Y] [Fmt Z] : Code X Y → Code Y Z → Code X Z
  | branch [Fmt X] [Fmt Y] : Gate X Bool → Code X Y → Code X Y → Code X Y
  | scan [Fmt X] [Fmt A] [Fmt Y] : Code (X × A × Y) Y → Code (X × List A × Y) Y
  | loop [Fmt X] [Fmt Y] : Gate X ℕ → Gate X Y → Code (X × ℕ × Y) Y → Code X Y

/-- Budgeted large-step semantics. An iteration receives its index and the *previous*
state, together with an immutable reference to the parameter tuple. -/
inductive Runs (M : ℕ) : {X Y : Type} → [Fmt X] → [Fmt Y] → Code X Y → X → Y → ℕ → Prop where
  | gate [Fmt X] [Fmt Y] {g : Gate X Y} {x : X} {y : Y} {t : ℕ} :
    g.val x = y → g.safe M x → g.size ≤ t → Runs M (.gate g) x y t
  | bind [Fmt X] [Fmt Y] [Fmt Z] {p : Code X Y} {q : Code (X × Y) Z} {x y z a b t} :
    Runs M p x y a → Runs M q (x,y) z b → a+b+1 ≤ t → Runs M (.bind p q) x z t
  | seq [Fmt X] [Fmt Y] [Fmt Z] {p : Code X Y} {q : Code Y Z} {x y z a b t} :
    Runs M p x y a → Runs M q y z b → a+b+1 ≤ t → Runs M (.seq p q) x z t
  | branch [Fmt X] [Fmt Y] {g : Gate X Bool} {p q : Code X Y} {x y a t} :
    g.safe M x → Runs M (if g.val x then p else q) x y a →
    a+g.size+1 ≤ t → Runs M (.branch g p q) x y t
  | scanNil [Fmt X] [Fmt A] [Fmt Y] {p : Code (X × A × Y) Y} {x y t} :
    1 ≤ t → Runs M (.scan p) (x,[],y) y t
  | scanCons [Fmt X] [Fmt A] [Fmt Y] {p : Code (X × A × Y) Y} {x a as y z u b c t} :
    Runs M p (x,a,y) z b → Runs M (.scan p) (x,as,z) u c →
    b+c+5 ≤ t → Runs M (.scan p) (x,a::as,y) u t
  | loop [Fmt X] [Fmt Y] {n : Gate X ℕ} {s : Gate X Y} {body : Code (X × ℕ × Y) Y} {x : X}
      {k t : ℕ} (v : ℕ → Y) (b : ℕ → ℕ) :
    n.val x = k → k ≤ M → s.val x = v 0 → n.safe M x → s.safe M x →
    (∀ i < k, Runs M body (x,i,v i) (v (i+1)) (b i)) →
    (n.size + s.size + 2 + ∑ i ∈ Finset.range k, (b i + 3)) ≤ t →
    Runs M (.loop n s body) x (v k) t

def run {X Y : Type} [Fmt X] [Fmt Y] : Code X Y → X → Y
  | @Code.gate _ _ _ _ g, x => g.val x
  | @Code.bind _ _ _ _ _ _ p q, x => run q (x, run p x)
  | @Code.seq _ _ _ _ _ _ p q, x => run q (run p x)
  | @Code.branch _ _ _ _ g p q, x => if g.val x then run p x else run q x
  | @Code.scan _ _ _ _ _ _ p, x => x.2.1.foldl (fun y a => run p (x.1,a,y)) x.2.2
  | @Code.loop _ _ _ _ n s b, x => Nat.rec (s.val x) (fun i y => run b (x,i,y)) (n.val x)

/-- The trajectories supplied to Runs cannot choose answers. The total interpreter
does not consume trajectories, clock bounds, witness functions or coefficients. -/
theorem Runs.exact {M t : ℕ} {X Y : Type} [Fmt X] [Fmt Y] {p : Code X Y} {x : X} {y : Y}
    (h : Runs M p x y t) : run p x = y := by
  induction h with
  | gate hv _ _ => exact hv
  | bind _ _ _ hp hq => rw [run,hp,hq]
  | seq _ _ _ hp hq => rw [run,hp,hq]
  | branch _ _ _ ih => rw [run]; split <;> simp_all
  | scanNil _ => rfl
  | scanCons _ _ _ hp hq =>
    rw [run] at hq
    rw [run]
    dsimp only [List.foldl] at hq ⊢
    rw [hp,hq]
  | @loop X Y _ _ n s body x k t v b hlen _ init _ _ _ _ ih =>
    rw [run, hlen]
    suffices ∀ j ≤ k, Nat.rec (s.val x) (fun i y => run body (x,i,y)) j = v j from this k le_rfl
    intro j hj
    induction j with
    | zero => exact init
    | succ j hr =>
      change run body (x, j, Nat.rec (s.val x) (fun i y => run body (x,i,y)) j) = _
      rw [hr (by omega)]
      exact ih j hj

end RealT4.Machine

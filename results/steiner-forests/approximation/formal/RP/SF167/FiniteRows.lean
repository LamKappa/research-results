import RP.SF167.Constants
/-! Executable, finite-row operations for tree price elimination.
All candidate lists are supplied in a fixed order. -/
namespace R67.ForestDP
variable {V E R : Type} [DecidableEq V] [DecidableEq E]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {x y v : V} {i : E} {cost : V → R}


def argmin (cost : V → R) : List V → V → V
  | [],x => x
  | v::l,x => argmin cost l (if cost v < cost x then v else x)

omit [DecidableEq V] [AddCommMonoid R] [IsOrderedAddMonoid R] in
theorem minimum (cost : V → R) (l : List V) (x : V) :
    let a := argmin cost l x
    (a=x ∨ a ∈ l) ∧ cost a ≤ cost x ∧ ∀ v ∈ l, cost a ≤ cost v := by
  induction l generalizing x with
  | nil => simp [argmin]
  | cons v l ih =>
    rw [argmin]
    dsimp only
    split
    next h =>
      obtain ⟨h0,h1,h2⟩ := ih v
      exact ⟨.inr (List.mem_cons.mpr h0),h1.trans h.le,
        fun _ hv => (List.mem_cons.mp hv).elim (fun h => h.symm ▸ h1) (h2 _)⟩
    next h =>
      obtain ⟨h0,h1,h2⟩ := ih x
      exact ⟨h0.imp_right (List.mem_cons_of_mem _),h1,
        fun _ hv => (List.mem_cons.mp hv).elim
          (fun he => by rw [he];exact h1.trans (le_of_not_gt h)) (h2 _)⟩

def lookup {A : Type} (x : V) (fallback : A) : List (V × A) → A
  | [] => fallback
  | (v,a)::l => if x=v then a else lookup x fallback l

theorem lookup_tab {A : Type} (d : A) (f : V → A) (l : List V) (hx : x ∈ l) :
    lookup x d (l.map fun i => (i,f i)) = f x := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    rw [List.map_cons,lookup]
    split
    next h => rw [h]
    next h => exact ih ((List.mem_cons.mp hx).resolve_left h)

structure Input (V E R : Type) where
  vertices : List V
  ends : E → V × V
  allowed : V → List V
  pairCost : E → V → V → R

variable (a : Input V E R)
structure Leaf (V E : Type) where
  x : V
  y : V
  edge : E

abbrev Unary (V R : Type) := V → V → R
abbrev Table (V R : Type) := List (V × V × R)

def fee (f : Unary V R) (w : Leaf V E) (b e : V) :=
  f w.x e + if (a.ends w.edge).1=w.x then a.pairCost w.edge e b else a.pairCost w.edge b e

def row (f : Unary V R) (w : Leaf V E) (b : V) :=
  let z := argmin (fee a f w b) (a.allowed w.x) w.x
  (z,fee a f w b z)
def tab (f : Unary V R) (w : Leaf V E) : Table V R :=
  a.vertices.map fun b => (b,row a f w b)
def update (f : Unary V R) (w : Leaf V E) (table : Table V R) : Unary V R :=
  fun v b => f v b + if v=w.y then (lookup b (w.x,0) table).2 else 0

def readRow (w : Leaf V E) (table : Table V R) (z : V → V) :=
  let c := (lookup (z w.y) (w.x,0) table).1
  fun v => if v=w.x then c else z v

def solve : List (Leaf V E) → Unary V R → V → V
  | [],f => fun v => argmin (f v) (a.allowed v) v
  | w::tail,f =>
    let table := tab a f w
    let z := solve tail (update f w table)
    readRow w table z

omit [DecidableEq E] [IsOrderedAddMonoid R] in
theorem tab_length (w : Leaf V E) (f : Unary V R) : (tab a f w).length = a.vertices.length :=
  List.length_map _

omit [DecidableEq E] [IsOrderedAddMonoid R] in
theorem tab_correct (w : Leaf V E) (f : Unary V R) (b : V) (h : b ∈ a.vertices) :
    lookup b (w.x,0) (tab a f w) = row a f w b := lookup_tab _ _ _ h

end R67.ForestDP

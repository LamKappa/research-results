import ST.Addendum.Textbook
/-! The full-component partition relaxation. The tree of a
column has no internal terminal. Its leaves are exactly the nominated
terminal set. Different supports of the same leaf set are different columns.
These columns can be compared with the terminal-subset relaxation. -/
namespace ST.Full
open KSum Physical

def Incident (G : Network V E) (e : E) (x : V) :=
  (G.ends e).1 = x ∨ (G.ends e).2 = x

def Leaf (G : Network V E) (F : Finset E) (x : V) :=
  ∃! e, e ∈ F ∧ Incident G e x

variable {V E : Type} [DecidableEq V] [DecidableEq E]

structure Component (G : Network V E) (T Q : Finset V) (F : Finset E) : Prop where
  terminal : Q ⊆ T
  two : 2 ≤ Q.card
  tree : Tree G Q F
  leaves : ∀ v, Leaf G F v ↔ v∈Q
  internal : ∀ v∈T, v ∈ vertices G Q F → v ∈ Q

abbrev Index (V E : Type) := Finset V × Finset E

variable [Fintype V] [Fintype E]
noncomputable def cols (G : Network V E) (T : Finset V) : Finset (Index V E) := by
  classical
  exact Finset.univ.filter fun i => Component G T i.1 i.2

def Feasible (G : Network V E) (T : Finset V) (y : Index V E → ℝ) :=
  (∀ i∈cols G T, 0 ≤ y i) ∧
  ∀ P, Blocks.Partition T P → ((P.card-1:ℕ):ℝ) ≤
    ∑ i∈cols G T, y i * (((Blocks.hits P i.1).card-1:ℕ):ℝ)

noncomputable def total (G : Network V E) (T : Finset V) (c : E → ℝ) (y : Index V E → ℝ) :=
  ∑ i∈cols G T, y i * bill c i.2

def values (G : Network V E) (T : Finset V) (c : E → ℝ) : Set ℝ :=
  {z | ∃ y, Feasible G T y ∧ total G T c y = z}

/-- For every feasible graph, each formulation simulates the other at
    no additional cost, and the attained minima coincide. -/
def SameLP : Prop :=
  ∀ {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (G : Network V E) (T : Finset V) (c : E → ℝ) (_ : ∀ i,0≤c i)
    (_ : ∃ F, spans G F T),
    (∀ x, Blocks.Feasible T x → ∃ y, Feasible G T y ∧ total G T c y ≤ Blocks.total G T c x) ∧
    (∀ y, Feasible G T y → ∃ x, Blocks.Feasible T x ∧ Blocks.total G T c x ≤ total G T c y) ∧
    (IsLeast (Blocks.values G T c) (valLP G T c) ∧
     IsLeast (values G T c) (valLP G T c))

end ST.Full

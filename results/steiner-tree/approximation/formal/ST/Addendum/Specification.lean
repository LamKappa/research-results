import ST.Addendum.Binary
import ST.Addendum.Textbook
/-! A direct external statement, with computational output, unnamed
partition blocks and tree minima. The two clauses describe one machine
on raw records and on arbitrary public numberings of an abstract graph. -/
namespace ST.Bare
open KSum BT BT.One Physical

def bundled (G : Network V E) (ts : List V) (w : E → ℚ)
    {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m) : Input :=
  ⟨n,List.ofFn (fun j =>
    let i := e.symm j
    ((u (G.ends i).1,u (G.ends i).2),(w i).num.natAbs,(w i).den)),ts.map u⟩

def graph (g : Input) : Network (Fin g.1) (Fin g.2.1.length) :=
  ⟨fun i => (g.2.1.get i).1⟩
def valid (g : Input) : Prop := ∀ i : Fin g.2.1.length, 0 < (g.2.1.get i).2.2
def price (g : Input) (i : Fin g.2.1.length) : ℚ :=
  ((g.2.1.get i).2.1:ℚ) / (g.2.1.get i).2.2

section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Network V E) (T : Finset V) (c : E → ℝ)

/-- Optional physical columns. Even trees with the same leaf set may
    be supplied under different indices, each with its own actual price. -/
def Families (F : Finset E) : Prop :=
  ∀ {A : Type} (I : Finset A) (leaves : A → Finset V) (edges : A → Finset E) (x : A → ℝ),
    (∀ i∈I, leaves i ⊆ T ∧ 2 ≤ (leaves i).card ∧ spans G (edges i) (leaves i)) →
    (∀ i∈I, 0 ≤ x i) →
    (∀ P, Blocks.Partition T P → ((P.card-1:ℕ):ℝ) ≤
      ∑ i∈I, x i * (((Blocks.hits P (leaves i)).card-1:ℕ):ℝ)) →
    bill c F ≤ factor * (∑ i∈I, x i * bill c (edges i))

def Quality (F : Finset E) : Prop :=
  Tree G T F ∧ spans G F (vertices G T F) ∧
  (∀ Q ∈ Blocks.sets T, IsLeast (Blocks.supports G Q c) (Blocks.price G Q c)) ∧
  (∃ opt L, IsLeast (Blocks.supports G T c) opt ∧
    IsLeast (Blocks.values G T c) L ∧ 0 ≤ L ∧ L ≤ opt ∧
    (opt = 0 → bill c F = 0) ∧
    (0 < opt → bill c F < (277/200:ℝ) * opt) ∧
    (T.card ≤ 1 → opt=0 ∧ L=0) ∧ bill c F ≤ factor * L) ∧
  (∀ x, Blocks.Feasible T x → bill c F ≤ factor * Blocks.total G T c x) ∧
  Families G T c F

def Output {m : ℕ} (d : E ≃ Fin m) (y : List Bool) : Prop :=
  (y=[false] ↔ ¬∃ F, spans G F T) ∧
  ((∃ F, spans G F T) →
    ∃ l : List E, l.Nodup ∧
      y = true :: Wire.natCodec.list.put (l.map fun i => (d i).val) ∧
      parse y = some (l.map fun i => (d i).val) ∧
      (T.card ≤ 1 → l=[] ∧ vertices G T l.toFinset=T) ∧
      Quality G T c l.toFinset)
end

def Execution (p : Turing.Machine) (d : ℕ) (g : Input) :=
  let x := bits g
  let y := answer g
  size g ≤ x.length ∧ x.length ≤ 5 * size g ∧
  Ran p x y ((x.length+2)^d) ∧ Turing.Runs p x y ((size g+2)^(3*d)) ∧
  (∀ y' b, Turing.Runs p x y' b → y'=y)

/-- The two clauses use the same finite program and the very same answer.
    Input with only three fields, including non-reduced positive denominators.
    The second clause is stable under arbitrary vertex and physical edge names. -/
def Claim : Prop :=
  ∃ (p : Turing.Machine) (d : ℕ),
    factor = (Real.log 4 - 1306/1000000)*(1+1/1000000)/(1-1/1000000) ∧
    factor < (138499114/100000000:ℝ) ∧ (138499114/100000000:ℝ) < 277/200 ∧
    (∀ g : Input, Execution p d g ∧
      (valid g → Output (graph g) g.2.2.toFinset (fun i => (price g i:ℝ))
        (Equiv.refl _) (answer g))) ∧
    (∀ {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
      (G : Network V E) (ts : List V) (w : E → ℚ) (_ : ∀ i, 0 ≤ w i)
      {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m),
      let g := bundled G ts w u e
      valid g ∧ Execution p d g ∧ Output G ts.toFinset (fun i => (w i:ℝ)) e (answer g))

end ST.Bare

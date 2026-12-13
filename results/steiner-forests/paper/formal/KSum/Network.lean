import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical input

A network is an endpoint table indexed by edge IDs. A step may use
either orientation of a paid edge. A walk is the reflexive transitive
closure of that step relation, so an isolated terminal represents a
component even when the purchased set is empty.
-/

namespace KSum

structure Network (V E : Type*) where
  ends : E → V × V

namespace Network
variable {V E : Type*} (G : Network V E) {paid : E → Bool} {u v w : V}

def Adj (useID : E → Bool) (x y : V) :=
  ∃ i, useID i = true ∧ (G.ends i = (x, y) ∨ G.ends i = (y, x))

abbrev Reach (useID : E → Bool) := Relation.ReflTransGen (G.Adj useID)

theorem compose (p : G.Reach paid u v) (q : G.Reach paid v w) : G.Reach paid u w :=
  p.trans q

theorem adj_symm (step : G.Adj paid u v) : G.Adj paid v u := by
  simpa only [Adj, or_comm] using step

def incidentAt (useID : E → Bool) (x : V) := ∃ y, G.Adj useID x y

theorem incident (p : G.Reach paid u v) :
    u = v ∨ G.incidentAt paid u ∧ G.incidentAt paid v := by
  by_cases eq : u = v
  · exact Or.inl eq
  obtain ⟨x,hx,_⟩ := p.cases_head.resolve_left eq
  obtain ⟨y,_,hy⟩ := p.cases_tail.resolve_left (Ne.symm eq)
  exact Or.inr ⟨⟨x,hx⟩,⟨y,G.adj_symm hy⟩⟩

end Network
end KSum

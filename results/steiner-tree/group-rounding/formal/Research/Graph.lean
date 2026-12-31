namespace Research

/-- An active-edge set is a membership test over physical edge IDs. -/
abbrev EdgeSet (E : Type _) := E → Bool

namespace EdgeSet

def union (a b : EdgeSet E) : EdgeSet E := fun e => a e || b e

def inter (a b : EdgeSet E) : EdgeSet E := fun e => a e && b e

end EdgeSet

/-- Edge identity is independent of endpoint identity, so parallel edges are allowed. -/
structure PhysicalGraph (V : Type _) (E : Type _) where
  ends : E → V × V

namespace PhysicalGraph

variable {V E : Type _} (g : PhysicalGraph V E)

def Adj (edges : EdgeSet E) (u v : V) : Prop :=
  ∃ e, edges e = true ∧ (g.ends e = (u, v) ∨ g.ends e = (v, u))

def Touches (edges : EdgeSet E) (u : V) : Prop :=
  ∃ v, g.Adj edges u v

/-- Reachability by a finite walk, including the empty walk. -/
inductive Reach (edges : EdgeSet E) (start : V) : V → Prop where
  | refl : Reach edges start start
  | snoc : Reach edges start u → g.Adj edges u v → Reach edges start v

abbrev Demands (V : Type _) := V → V → Prop

def Feasible (edges : EdgeSet E) (demands : Demands V) : Prop :=
  ∀ ⦃s t⦄, demands s t → g.Reach edges s t

/-- Every original terminal and every vertex incident to both kept and removed edges. -/
def Interface (kept removed : EdgeSet E) (demands : Demands V) (u : V) : Prop :=
  (∃ v, demands u v ∨ demands v u) ∨ (g.Touches kept u ∧ g.Touches removed u)

/-- Preserve each removed-only connection between interface vertices in the new edge union. -/
def Preserves (kept removed inserted : EdgeSet E) (demands : Demands V) : Prop :=
  ∀ ⦃u v⦄, g.Interface kept removed demands u → g.Interface kept removed demands v →
    g.Reach removed u v → g.Reach (kept.union inserted) u v

theorem adj_symm {edges : EdgeSet E} {u v : V} (h : g.Adj edges u v) :
    g.Adj edges v u := by
  obtain ⟨e, active, ends⟩ := h
  exact ⟨e, active, ends.symm⟩

theorem adj_union {a b : EdgeSet E} {u v : V} :
    g.Adj (a.union b) u v ↔ g.Adj a u v ∨ g.Adj b u v := by
  constructor
  · rintro ⟨e, active, ends⟩
    cases ha : a e <;> cases hb : b e <;> simp [EdgeSet.union, ha, hb] at active
    · exact Or.inr ⟨e, hb, ends⟩
    · exact Or.inl ⟨e, ha, ends⟩
    · exact Or.inl ⟨e, ha, ends⟩
  · rintro (⟨e, active, ends⟩ | ⟨e, active, ends⟩)
    · exact ⟨e, by simp [EdgeSet.union, active], ends⟩
    · exact ⟨e, by simp [EdgeSet.union, active], ends⟩

namespace Reach

theorem trans {edges : EdgeSet E} {u v w : V}
    (left : g.Reach edges u v) (right : g.Reach edges v w) : g.Reach edges u w := by
  induction right with
  | refl => exact left
  | snoc _ step ih => exact ih.snoc step

theorem eq_or_touches {edges : EdgeSet E} {u v : V} (walk : g.Reach edges u v) :
    u = v ∨ (g.Touches edges u ∧ g.Touches edges v) := by
  induction walk with
  | refl => exact Or.inl rfl
  | @snoc x y _ step ih =>
    refine Or.inr ⟨?_, ⟨x, g.adj_symm step⟩⟩
    rcases ih with rfl | ⟨first, _⟩
    · exact ⟨y, step⟩
    · exact first

end Reach
end PhysicalGraph
end Research

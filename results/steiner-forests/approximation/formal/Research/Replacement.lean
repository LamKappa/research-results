import Research.Graph

namespace Research.PhysicalGraph

variable {V E : Type _} (g : PhysicalGraph V E)

theorem feasible_replace {kept removed inserted : EdgeSet E} {demands : Demands V}
    (old : g.Feasible (kept.union removed) demands)
    (preserves : g.Preserves kept removed inserted demands) :
    g.Feasible (kept.union inserted) demands := by
  intro s t demand
  have start : g.Interface kept removed demands s := Or.inl ⟨t, Or.inl demand⟩
  have finish : g.Interface kept removed demands t := Or.inl ⟨s, Or.inr demand⟩
  have close {a x : V}
      (anchor : g.Interface kept removed demands a ∨ g.Touches kept a)
      (endPoint : g.Interface kept removed demands x ∨ g.Touches kept x)
      (prefixWalk : g.Reach (kept.union inserted) s a) (suffixWalk : g.Reach removed a x) :
      g.Reach (kept.union inserted) s x := by
    rcases suffixWalk.eq_or_touches g with rfl | ⟨ha, hx⟩
    · exact prefixWalk
    have toInterface {v : V} (hv : g.Interface kept removed demands v ∨ g.Touches kept v)
        (hr : g.Touches removed v) : g.Interface kept removed demands v :=
      hv.elim id (fun hk => Or.inr ⟨hk, hr⟩)
    exact prefixWalk.trans g (preserves (toInterface anchor ha) (toInterface endPoint hx) suffixWalk)
  -- Keep a checked prefix and the final removed-only segment of each old prefix.
  have split {x : V} (walk : g.Reach (kept.union removed) s x) :
      ∃ a, (g.Interface kept removed demands a ∨ g.Touches kept a) ∧
        g.Reach (kept.union inserted) s a ∧ g.Reach removed a x := by
    induction walk with
    | refl => exact ⟨s, Or.inl start, .refl, .refl⟩
    | @snoc x y _ step ih =>
      obtain ⟨a, anchor, prefixWalk, suffixWalk⟩ := ih
      rcases (g.adj_union.mp step) with keptStep | removedStep
      · have checked := close anchor (Or.inr ⟨y, keptStep⟩) prefixWalk suffixWalk
        exact ⟨y, Or.inr ⟨x, g.adj_symm keptStep⟩,
          checked.snoc (g.adj_union.mpr (Or.inl keptStep)), .refl⟩
      · exact ⟨a, anchor, prefixWalk, suffixWalk.snoc removedStep⟩
  obtain ⟨a, anchor, prefixWalk, suffixWalk⟩ := split (old demand)
  exact close anchor (Or.inl finish) prefixWalk suffixWalk

end Research.PhysicalGraph

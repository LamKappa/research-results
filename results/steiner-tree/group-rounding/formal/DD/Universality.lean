import DD.Named

namespace DD.Names
open KSum BT BT.One
noncomputable section
/-! Finite graphs with arbitrary vertex and edge types are represented
by their numbered binary lists. The labels used to identify the original
edges are exactly those of the input. -/
def General :=
  ∃ (M : Turing.Machine) (d : ℕ), ∀ {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : Network V E) (cost : E → ℚ) (ts : List V), (∀ i, 0 ≤ cost i) →
    ∀ {n m : ℕ} (a : V ≃ Fin n) (b : E ≃ Fin m),
      let g := numbered G cost ts a b
      ∃ y, Turing.Runs M (encode g) y (((encode g).length + 2)^d) ∧
        (∀ z s, Turing.Runs M (encode g) z s → z = y) ∧
        read G cost ts a b y

theorem all_names (h : Goal) : General := by
  obtain ⟨p,d,result⟩ := h
  refine ⟨p,d,?_⟩
  intro V E _ _ G c ts hc n m a b g
  obtain ⟨y,run,only,ok⟩ := result g (numbered_ok G c ts a b)
  exact ⟨y,run,only,restore G c ts a b hc y ok⟩
end
end DD.Names

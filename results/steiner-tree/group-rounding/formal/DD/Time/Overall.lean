import DD.Sparse.Output
import DD.Time.Engine
/-! One bit machine with the same output as the whole multi-scale
algorithm. A bounded-scale purchase must be supplied with both its
correctness and its uniform access theorem. -/
namespace DD.Time
open KSum BT
variable {Buy : ∀ g : Input, Scale.Engine (Sparse.Support g)
  (Scale.Edge (Sparse.Support g) (Edges g))}

def Uniform (B : ∀ g : Input, Scale.Engine (Sparse.Support g)
    (Scale.Edge (Sparse.Support g) (Edges g))) :=
  ∀ {Γ : Scope} (g : Γ.I → Input), Computable Γ (fun i => B (g i))

theorem realize (m : Uniform Buy) (W : ℕ) : Sparse.Realizable (Sparse.run Buy W) := by
  intro Γ g h
  obtain ⟨graph,terms⟩ := Sparse.decode_time (g:=g) h
  exact graph.solve (m (Γ:=Γ) g) terms h.length h.listLength W

theorem result {α : ℝ} {W : ℕ} (m : Uniform Buy) (u : 0 < W) (a : 0 ≤ α)
    (good : ∀ g, Scale.Good (Buy g) (2^W) α) (s : α*(1+4/(W:ℝ)) < 23/18) : Goal :=
  Sparse.equipped (realize m W) u α a good s

end DD.Time

import DD.Time.Column
import DD.Time.Overall
import DD.Window
/-! The single deterministic execution and the cost bound of the exact
same physical edge set. No required input contains the comparison
support or an objective-value estimate. -/
namespace DD
open KSum BT BT.One Price
noncomputable section

def buyer (W : ℕ) (g : Input) :
    Scale.Engine (Sparse.Support g) (Scale.Edge (Sparse.Support g) (Edges g)) :=
  Column.request (2^W)

def algorithm (W : ℕ) (g : Input) := Sparse.run (buyer W) W g
def outputWord (W : ℕ) (g : Input) := Sparse.readback g (algorithm W g)

theorem runs_uniformly (W : ℕ) : Time.Uniform (buyer W) := by
  intro Γ g
  exact Time.implement (Γ:=Γ) (V:=fun i => Sparse.Support (g i))
    (E:=fun i => Scale.Edge (Sparse.Support (g i)) (Edges (g i))) (2^W)

theorem artifact (W : ℕ) :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Input,
      Turing.Runs p (encode g) (outputWord W g) (((encode g).length+2)^d) :=
  Sparse.machine (Time.realize (runs_uniformly W) W)

theorem performance (W : ℕ) (g : Input) :
    Scale.Good (buyer W g) (2^W) (beta+η) :=
  Column.performance treeComparison (Nat.pow_pos (by decide))

theorem physical (W : ℕ) (u : 0 < W) (s : (beta+η)*(1+4/(W:ℝ)) < 23/18)
    (g : Input) (ok : valid g) : Output g (outputWord W g) :=
  Sparse.global_output (buyer W) W u (beta+η)
    (add_nonneg beta_pos.le (by norm_num [η])) (performance W) s g ok

theorem precise_result (W : ℕ) (u : 0 < W) (s : (beta+η)*(1+4/(W:ℝ)) < 23/18) :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Input, valid g →
      Turing.Runs p (encode g) (outputWord W g) (((encode g).length+2)^d) ∧
      (∀ z t, Turing.Runs p (encode g) z t → z = outputWord W g) ∧
      Output g (outputWord W g) := by
  obtain ⟨p,d,run⟩ := artifact W
  exact ⟨p,d,fun g ok => ⟨run g,fun _ _ h => h.deterministic (run g),physical W u s g ok⟩⟩

theorem realized (W : ℕ) (u : 0 < W) (s : (beta+η)*(1+4/(W:ℝ)) < 23/18) : Goal := by
  obtain ⟨p,d,all⟩ := precise_result W u s
  exact ⟨p,d,fun g ok => ⟨_,all g ok⟩⟩

theorem steinerTree2318 : Goal :=
  realized Price.offset (by decide) Price.strict

end
end DD

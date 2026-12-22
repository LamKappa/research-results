import RP.SF167.Sparse

/-! Combined guarantee on every input list, before the time analysis. -/
namespace R67.Input.Sparse
open Finset
noncomputable section
variable {n : ℕ}

def guarantee (a : Instance n) : Prop :=
  (∀ F, a.graph.serves F → ∃ z, Matrix.original z=Net.paidBits F ∧
    Matrix.holds (program a).rows z) ∧
  bits a ≤ a.edges.length*(430+8*widthOf (extent a)) ∧
  (if a.graph.possible then
    (∃ H x z, solve a=some H ∧
      (∀ d : a.Name, a.graph.walk H (a.needs.get d).1 (a.needs.get d).2) ∧
      a.graph.forest H ∧ a.graph.Covers ∅ x ∧ Matrix.holds (program a).rows z ∧
      IsLeast (Solver.cutValues a.graph) (a.graph.value x:ℝ) ∧
      IsLeast (Matrix.realCosts (program a)) (((program a).minimize.eval z):ℝ) ∧
      a.graph.value x ≤ (program a).minimize.eval z ∧
      (program a).minimize.eval z ≤ a.graph.opt ∅ ∧
      a.graph.opt ∅ ≤ a.graph.bill H ∧
      a.graph.bill H ≤ (33567/20000) * (program a).minimize.eval z) ∧
    (∀ j, ∃ H,draw a j=some H ∧ a.graph.serves H ∧ a.graph.forest H) ∧
    (∑ j : Fin (2^bits a),a.graph.bill ((draw a j.val).getD ∅)) ≤
       ((2^bits a:ℕ):ℚ)*((33567/20000)*a.graph.opt ∅) ∧
    (a.graph.opt ∅=0 → ∃ H,solve a=some H ∧ (∀ j,draw a j=some H) ∧ a.graph.bill H=0)
  else
    solve a=none ∧ (∀ j,draw a j=none) ∧ Matrix.realCosts (program a)=∅ ∧ ¬∃ F,a.graph.serves F)

theorem complete (a : Instance n) : guarantee a := by
  refine ⟨fun _ h => valid_for_all a h,budget a,?_⟩
  split
  next h => exact ⟨optimal_values a h,always a h,expected a h,zero a h⟩
  next h => exact impossible a h
end
end R67.Input.Sparse

import RP.Tempo.PrintLP

/-! These bit programs only require a well-formed input. Neither an
optimal solution nor its cost, a separating oracle or an LP solution is
provided to any of them. The budget is computed before drawing the coins. -/
namespace Tempo.Report
open R85 R85.Input QCode Stack Source
noncomputable section

def ExactMinima (p : Sheet) :=
  ∃ H x z, p.answer=some H ∧
    (∀ d : p.a.Name, p.a.graph.walk H (p.a.needs.get d).1 (p.a.needs.get d).2) ∧
    p.a.graph.forest H ∧ p.a.graph.Covers ∅ x ∧ R85.Matrix.holds p.matrix.rows z ∧
    IsLeast (Solver.cutValues p.a.graph) (p.a.graph.value x:ℝ) ∧
    IsLeast (R85.Matrix.realCosts p.matrix) ((p.matrix.minimize.eval z):ℝ) ∧
    p.a.graph.value x ≤ p.matrix.minimize.eval z ∧
    p.matrix.minimize.eval z ≤ p.a.graph.opt ∅ ∧
    p.a.graph.opt ∅ ≤ p.a.graph.bill H ∧
    p.a.graph.bill H ≤ (3377/2000) * p.matrix.minimize.eval z

def quality (p : Sheet) : Prop :=
  p.a.graph.returned p.answer (3377/2000) ∧
  (∀ F,p.a.graph.serves F → ∃ z,R85.Matrix.original z=Net.paidBits F ∧
    R85.Matrix.holds p.matrix.rows z) ∧
  (if p.a.graph.possible then
    ExactMinima p ∧
    (∀ j,∃ F,Sparse.draw p.a j=some F ∧ p.a.graph.serves F ∧ p.a.graph.forest F) ∧
    (∑ j : Fin (2^Sparse.bits p.a),p.a.graph.bill ((Sparse.draw p.a j.val).getD ∅)) ≤
      ((2^Sparse.bits p.a:ℕ):ℚ)*((3377/2000)*p.a.graph.opt ∅) ∧
    (p.a.graph.opt ∅=0 →
      ∃ F,p.answer=some F ∧ (∀ j,Sparse.draw p.a j=some F) ∧ p.a.graph.bill F=0)
   else
     p.answer=none ∧ (∀ j,Sparse.draw p.a j=none) ∧ R85.Matrix.realCosts p.matrix=∅ ∧
     ¬∃ F,p.a.graph.serves F)

theorem correct (p : Sheet) : quality p := by
  refine ⟨p.sound,fun _ h => Sparse.valid_for_all _ h,?_⟩
  split
  next h => exact ⟨Sparse.optimal_values _ h,Sparse.always _ h,Sparse.expected _ h,Sparse.zero _ h⟩
  next h => exact Sparse.impossible _ h

def scale (x : Tape) (n k : ℕ) := min ((n+2)^k) ((x.length+2)^k)
structure Executes (solve price quota draw : Cmd) (k : ℕ) (p : Sheet) : Prop where
  answer : Complete solve (encode p.supply) (encode (word p.answer))
    (scale (encode p.supply) p.bits k)
  linear : Complete price (encode p.supply) (Sparse.encode p.a)
    (scale (encode p.supply) p.bits k)
  budget : Complete quota (encode p.supply) (encode (word (Sparse.bits p.a)))
    (scale (encode p.supply) p.bits k)
  one : ∀ j : Fin (2^Sparse.bits p.a),
    let ins := encode (Toss.seeded p j).input
    Complete draw ins (encode (word (Sparse.draw p.a j.val))) (scale ins p.bits k)

theorem monotone {i j n : ℕ} (h : i≤j) (x : Tape) :
    scale x n i ≤ scale x n j :=
  min_le_min (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem whole :
    ∃ solve print count sample : Cmd,∃ k : ℕ,∀ p : Sheet,
      Executes solve print count sample k p ∧ quality p ∧
      Sparse.bits p.a ≤ p.a.edges.length*(261+8*widthOf (Sparse.extent p.a)) := by
  obtain ⟨a,i,ha⟩ := Sheet.time.binary
  obtain ⟨b,j,hb⟩ := Sheet.wire
  obtain ⟨c,u,hc⟩ := Source.budget.binary
  obtain ⟨e,v,he⟩ := Toss.timed.binary
  refine ⟨a,b,c,e,i+j+u+v,fun p => ⟨?_,correct p,Sparse.budget _⟩⟩
  refine ⟨more (ha p) (monotone (i:=i) (by omega) _),
    more (hb p) (monotone (i:=j) (by omega) _),
    more (hc p) (monotone (i:=u) (by omega) _),?_⟩
  intro t
  have h := he (Toss.seeded p t)
  rw [Toss.output,Toss.requested] at h
  exact more h (monotone (i:=v) (by omega) _)

end
end Tempo.Report

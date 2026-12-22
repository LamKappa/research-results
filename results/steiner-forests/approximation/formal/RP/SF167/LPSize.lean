import RP.SF167.RealCut
import RP.SF167.Entry
namespace R67.Solver
open Finset
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)
    {P F : Finset E} {es : List E} {x : E → ℚ}
open R67.Matrix

theorem first_rows (m v d n : ℕ) : baseCount m v d ≤ countAt m v d n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [countAt]; exact Nat.le_add_right _ _

omit [DecidableEq D] [DecidableEq E] in
theorem first_size : (initialRows g).rows.length ≤
    sizeAt (Fintype.card E) (Fintype.card V) (Fintype.card D) := by
  dsimp only [initialRows]
  rw [List.length_append,sizeAt]
  exact Nat.add_le_add (size_univ _ (fun _ => le_rfl))
    ((size_supports _ _).trans (first_rows _ _ _ _))

omit [DecidableEq D] [DecidableEq E] in
theorem first_width :
    Matrix.Width (width (Fintype.card E) (Fintype.card V)) (initialRows g).rows := by
  apply width_join _ (basic_width _ _)
  apply width_each
  intro i
  simp [Matrix.Width,width,Form.var,Form.constant]

theorem row_count : (program g).rows.length ≤
    sizeAt (Fintype.card E) (Fintype.card V) (Fintype.card D) := by
  rw [program];split
  · split
    · exact first_size _
    exact size_system _
  exact first_size _

theorem row_width :
    Matrix.Width (width (Fintype.card E) (Fintype.card V)) (program g).rows := by
  rw [program];split
  · split
    · exact first_width _
    exact system_width _
  exact first_width _

def numberOfTerms {Y : Type} (l : Matrix.Rows Y) :=
  (l.map fun r => r.left.terms.length+r.right.terms.length).sum

theorem width_bound {Y : Type} {m : ℕ} {r : Matrix.Rows Y} (h : Matrix.Width m r) :
    numberOfTerms r ≤ r.length*m := by
  induction r with
  | nil => simp [numberOfTerms]
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun r hr => h _ (List.mem_cons_of_mem _ hr))
    rw [numberOfTerms,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add h2 h1

theorem entries_bound :
    numberOfTerms (program g).rows ≤
      sizeAt (Fintype.card E) (Fintype.card V) (Fintype.card D) *
        width (Fintype.card E) (Fintype.card V) :=
  (width_bound (row_width _)).trans (Nat.mul_le_mul_right _ (row_count _))

end R67.Solver

namespace R67.Input.Instance
variable {n : ℕ} (a : Instance n)

theorem same_lp (hg : a.graph.possible) :
    ∃ H, a.solve=some H ∧ a.graph.serves H ∧ a.graph.forest H ∧
      sInf (Solver.cutValues a.graph) ≤ sInf (Matrix.realCosts a.program) ∧
      sInf (Matrix.realCosts a.program) ≤ (a.graph.opt ∅:ℝ) ∧
      a.graph.opt ∅ ≤ a.graph.bill H ∧
      (a.graph.bill H:ℝ) ≤ (33567/20000)*sInf (Matrix.realCosts a.program) :=
  Solver.exact_gap _ hg

theorem system_size :
    a.program.rows.length ≤ Matrix.sizeAt a.edges.length n a.needs.length ∧
    Matrix.Width (Matrix.width a.edges.length n) a.program.rows := by
  simpa only [program,ID,Name,Fintype.card_fin] using
    And.intro (Solver.row_count a.graph) (Solver.row_width a.graph)

end R67.Input.Instance

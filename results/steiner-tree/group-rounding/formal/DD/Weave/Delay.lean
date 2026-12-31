import DD.Weave.Note
namespace DD.Weave

theorem backlog_limit (x u : ℝ) (p c : Bool) : backlog x u p c < 4 := by
  unfold backlog; split_ifs <;> decide

theorem queue (x u : ℝ) (p c : Bool) :
    (backlog x u p c = 0 → p ∧ 5*x ≤ 8*u) ∧
    (backlog x u p c = 1 → p ∧ 2*x ≤ 5*u ∧ 8*u ≤ 5*x) ∧
    (backlog x u p c = 2 → (p ∧ 5*u ≤ 2*x) ∨ (¬p ∧ c ∧ 10*u ≤ x)) ∧
    (backlog x u p c = 3 → ¬p ∧ (c → x ≤ 10*u)) := by
  cases p <;> cases c <;> simp [backlog] <;> split_ifs <;> simp_all <;> linarith

theorem backlog_range {V : Type} (t : KSum.BTree V) : backlogOf t < 4 := by
  rw [backlogOf]
  split
  · decide
  · exact backlog_limit ..

namespace Delay

variable {x w v q : ℝ}
theorem wallA (p : 5*x ≤ 8*w) : x-w ≤ 3/8*x := by linarith
theorem wallB (p : 2*x ≤ 5*w) : x-w ≤ 3/5*x := by linarith

theorem falls
    (far : w ≤ x) (eq : q=x-w)
    (latch : 10*w ≤ x) : w ≤ x/10 ∧ 0 ≤ q := by constructor <;> linarith
end Delay
end DD.Weave

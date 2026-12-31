import BOne.Charged
import BOne.ChooseGrid
import BOne.OneList

/-! Full value expressions with projected rows chosen using the same
engine as the final moments. No information about values of skipped
trials, ranks or witnesses is supplied as input to the row choice. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
noncomputable section
namespace BOne.Size
open Word3 Word3.Carry Word3.Readback
variable {p m s q n b B κ w d k J : ℕ} [Fact p.Prime] {x : Instance}
variable (R : Engine p m s)

def allRows (n B κ k d : ℕ) (x : Instance) (j : Fin x.c) : Select.Row :=
  let tag := sampled R x k B n κ (d:=d)
  AnswerVector.assemble x B (n^κ) (2*p^k) j tag
    (fun c : Pattern d => tables R x (tag c) (p^k) B (n^κ) d (x.C j))

def collect (n B κ k d : ℕ) (x : Instance) :=
  AnswerVector.serialize x (allRows R n B κ k d x)

namespace Input
variable (h : Input x p m s q n k B κ d w) (he : Exact R)
include h he

theorem collected : collect R n B κ k d x = output R n B κ k d x := by
  have e : sampled R x k B n κ (d:=d) = selected p m s k n B κ x :=
    funext (h.sampled_eq he)
  unfold collect allRows
  rw [e]
  rfl

theorem grouped : x.Answers (collect R n B κ k d x) ∧ x.Rows (collect R n B κ k d x) := by
  rw [h.collected R he]
  exact ⟨h.answers he,h.rows he⟩

end Input

namespace Plan
variable {T : Parameters κ p m J b} (A : Plan T)

def full (n : ℕ) (x : Instance) :=
  collect (A.evaluate n) n (fixedBase κ) κ order (Parameters.dimension κ n) x

theorem full_eq (hn : A.start ≤ n) (hx : Admissible x n κ w) :
    A.full n x = A.runValues n x := by
  have h := A.ready hn hx
  exact h.collected _ (by rw [A.evaluate_eq];exact A.exact h.size)

theorem checked (hn : A.start ≤ n) (hx : Admissible x n κ w) :
    x.Answers (A.full n x) ∧ x.Rows (A.full n x) := by
  rw [A.full_eq hn hx]
  exact ⟨(A.values hn hx).1,(A.values hn hx).2.1⟩

theorem distinct {T' : Parameters (κ+3) p m J b} (V : Plan T')
    (hn : V.start ≤ n+2) {a : BOne.Single} (hx : Admissible a.input n κ w) :
    a.answers (a.single n (V.full (n+2))) :=
  a.with_fixed hx _ fun _ hy => (V.checked hn hy).2

end Plan

theorem grouped_lists (κ : ℕ) (hk : 0 < κ) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m : ℕ, ∃ T : Parameters κ p m flagSize truncation,
    ∀ a : ℕ, 0 < a → ∀ n : ℕ, Parameters.cutoff κ p m a ≤ n →
      ∀ w (x : Instance), Admissible x n κ w →
      x.Rows (collect (T.groupsOnly (blocks p m a invSlack n)) n (fixedBase κ) κ order
        (Parameters.dimension κ n) x) := by
  obtain ⟨p,hp,ht⟩ := parameters κ hk
  obtain ⟨m,⟨T⟩⟩ := ht.exists
  refine ⟨p,hp,m,T,?_⟩
  intro a ha n hn w x hx
  have h := T.input ha hn hx
  exact (h.grouped _ (T.groups_exact h.size.spos)).2

end BOne.Size

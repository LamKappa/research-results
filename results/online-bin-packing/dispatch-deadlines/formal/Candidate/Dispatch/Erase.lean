import Candidate.Dispatch.Placement
import Param.Policy

/-! From dated dispatches to the record model. The arbitrary value on
unpromised lists below has no effect on a single promised prefix. -/
noncomputable section
namespace OBP.Dispatch
variable {η : ℝ} {xs : List Item}

def records (s : Schedule) := (loads s).reverse

def Agrees (A : Rule η) (P : Param.Policy η) : Prop :=
  ∀ xs h, records (A.plan xs h) = P.run xs

theorem Agrees.count {A : Rule η} {P : Param.Policy η} (e : Agrees A P)
    (h : Param.Input η xs) : A.count xs h = P.count xs := by
  rw [Param.Policy.count,← e xs h]
  simp [Rule.count,records,loads]

theorem Agrees.bound {A : Rule η} {P : Param.Policy η} (e : Agrees A P) (p C : ℝ) :
    A.bound p C ↔ P.bound p C := by
  constructor
  · intro g xs hv
    rw [← e.count hv,← optimum_eq hv.1]
    exact g xs hv
  · intro g xs hv
    rw [e.count hv,optimum_eq hv.1]
    exact g xs hv

namespace Rule

variable (A : Rule η)

open Classical in
def erase : Param.Policy η where
  run xs := if h : Param.Input η xs then records (A.plan xs h) else []
  nil := by
    have h : Param.Input η [] := ⟨trivial,by simp⟩
    rw [dite_eq_left h,(A.valid [] h).empty]
    rfl
  step x xs h := by
    rw [dite_eq_left (prior h),dite_eq_left h]
    simpa [project,records] using A.update h (fun _ => true) (by simp)

theorem erase_agrees : Agrees A A.erase := by
  intro xs h
  simp [erase,h]

theorem erase_count (h : Param.Input η xs) :
    A.erase.count xs = A.count xs h := (A.erase_agrees.count h).symm

theorem erase_bound (p C : ℝ) : A.erase.bound p C ↔ A.bound p C :=
  (A.erase_agrees.bound p C).symm

end Rule
end OBP.Dispatch

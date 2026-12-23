import Engine
namespace UnknownLocations

variable {A B : List Job} {F : Planner} {p β : Rat} {j : Job}

/-- All input rows are delivered at time zero. The job order itself may be arbitrary. -/
def Simultaneous (A : List Job) := ∀ j ∈ A, j.time = 0

def waiting (xs : List Job) : State := ⟨[],0,0,0,xs⟩

theorem read_zero (p : Rat) (F : Planner) (h : Simultaneous B) (A : List Job) :
    B.foldl (step p F) (waiting A) = waiting (A ++ B) := by
  induction B generalizing A with
  | nil => simp
  | cons j l ih =>
    have eq := h j (by simp)
    have hn : ¬alarm p F (waiting A) < j.time := by
      unfold waiting alarm
      simp only [eq]
      grind
    have step_eq : step p F (waiting A) j = waiting (A ++ [j]) := by
      rw [step,ite_eq_right (fun h => hn h.2)]
      simp [add,waiting,eq]; grind
    rw [List.foldl_cons,step_eq, ih (fun x hx => h x (by simp [hx]))]
    simp

theorem walk_nn (M : Calendar A) (hj : j ∈ depot :: A) (sub : B ⊆ A) :
    0 ≤ walk j B := by
  induction B generalizing j with
  | nil => exact M.valid j hj depot (by simp)
  | cons y l ih =>
    obtain ⟨hy,sl⟩ := List.cons_subset.mp sub
    have mem := List.mem_cons.mpr (show y = depot ∨ y ∈ A from .inr hy)
    have := M.valid j hj y mem
    have := ih mem sl
    rw [walk]; grind

end UnknownLocations

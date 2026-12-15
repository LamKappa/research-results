import RealT4.Workspace
import RealT4.PrescribedRam

/-! The program names are closed terms, outside all input and probability
quantifiers. The original finite statements remain available in Main. -/
namespace RealT4.Ram

/-- Theorem R, every original target, Las Vegas. -/
theorem theoremR : LasVegas Random.program Within Correct :=
  randomized_time real_three_sum_las_vegas

/-- Theorem D, same specification, deterministic worst case. -/
theorem theoremD : Deterministic (Schedule.init Det.program) Within Correct :=
  deterministic_time real_three_sum_deterministic

/-- Corollary S, every third position with pairwise distinct indices.
The Las Vegas solver uses one tape across all of its splits. -/
theorem corollaryS :
    LasVegas Random.singleProgram Single DistinctCorrect ∧
    Deterministic (Schedule.init Det.singleProgram) Single DistinctCorrect :=
  ⟨randomized_time real_three_sum_single_las_vegas,
    deterministic_time real_three_sum_single_deterministic⟩

end RealT4.Ram

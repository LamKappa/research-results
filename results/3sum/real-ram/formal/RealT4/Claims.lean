import RealT4.EndToEnd

/-!
Main results for Real 3SUM.

* Within, Correct and Witness describe the ordinary input lists and an answer
  per original target, including a witness pair whenever the flag is true.
* DistinctCorrect and DistinctWitness specify the one-list zero-sum version.
* EndToEnd.LasVegas includes the entire bit space, a per-run contract and the
  squared sum of costs. Its denominator is the squared number of tapes.
* EndToEnd.WorstCase cubes the actual deterministic running time.

The clock includes streaming the returned answers. Theorems apply to exact real
addition, subtraction and comparison and to bounded-word integer control.
-/
namespace RealT4
open RealT4.EndToEnd

def Single (n : ℕ) (l : List ℝ) := l.length ≤ n

theorem three_length (n : ℕ) (x : Triple) (hx : Within n x) (out : List Board.Answer)
    (ok : Correct x out) : out.length ≤ n := ok.1.le.trans hx.2.2

theorem single_length (n : ℕ) (l : List ℝ) (hl : Single n l) (out : List Board.Answer)
    (ok : DistinctCorrect l out) : out.length ≤ n := ok.1.le.trans hl

/-- Per-input zero error, with expected exponent 3/2, three lists. -/
theorem threeRandomized : LasVegas Random.program Within Correct :=
  randomize three_length Random.three_las_vegas

/-- Per-input zero error, with expected exponent 3/2, one list. -/
theorem singleRandomized : LasVegas Random.singleProgram Single DistinctCorrect :=
  randomize single_length Random.single_las_vegas

/-- Worst-case exponent 5/3, three lists. -/
theorem threeDeterministic : WorstCase (Schedule.init Det.program) Within Correct :=
  EndToEnd.fix three_length Det.three_deterministic

/-- Worst-case exponent 5/3, one list. -/
theorem singleDeterministic : WorstCase (Schedule.init Det.singleProgram) Single DistinctCorrect :=
  EndToEnd.fix single_length Det.single_deterministic

/-- At every target, the returned flag is a decision, and a true flag
certifies the actual pair written in the output record. -/
theorem target_iff {x : Triple} {out : List Board.Answer} (h : Correct x out)
    {i : ℕ} (hi : i < x.2.2.length) :
    ∃ r, out[i]?=some r ∧ (r.1=true ↔ ∃ p, Witness x x.2.2[i] p) ∧
      (r.1=true → Witness x x.2.2[i] r.2) := by
  obtain ⟨r,hr,ok⟩ := h.2 i hi
  refine ⟨r,hr,?_⟩
  rcases ok with ⟨flag,yes⟩ | ⟨rfl,no⟩
  · exact ⟨iff_of_true flag ⟨_,yes⟩,fun _ => yes⟩
  · exact ⟨iff_of_false (by decide) no,fun h => by contradiction⟩

theorem distinct_iff {l : List ℝ} {out : List Board.Answer} (h : DistinctCorrect l out)
    {i : ℕ} (hi : i < l.length) :
    ∃ r, out[i]?=some r ∧ (r.1=true ↔ ∃ p, DistinctWitness l i p) ∧
      (r.1=true → DistinctWitness l i r.2) := by
  obtain ⟨r,hr,ok⟩ := h.2 i hi
  refine ⟨r,hr,?_⟩
  rcases ok with ⟨flag,yes⟩ | ⟨rfl,no⟩
  · exact ⟨iff_of_true flag ⟨_,yes⟩,fun _ => yes⟩
  · exact ⟨iff_of_false (by decide) no,fun h => by contradiction⟩

end RealT4

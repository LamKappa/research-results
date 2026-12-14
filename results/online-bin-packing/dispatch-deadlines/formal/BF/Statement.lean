import EF.Batch

/-! Best-Fit selects a feasible bin of largest current load.
A tie is broken by the first opening. -/
namespace OBP.BF

def IsBF (A : Online) : Prop :=
  EF.Obeys A (EF.Batch.select (fun _ newer older => older.sum < newer.sum))

def Upper : Prop := ∀ A, IsBF A → ∀ xs, Valid xs →
  10*(cost A xs:ℝ) ≤ 27*opt xs

def Lower : Prop := ∀ (r C : ℝ) (m : ℕ), r < 27/10 →
  ∃ xs, Valid xs ∧ m ≤ opt xs ∧ ∀ A, IsBF A → r*(opt xs:ℝ) + C < cost A xs

end OBP.BF

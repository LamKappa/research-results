import RP.SF165.Stop.Quote

/-! The second prize is paid pointwise at a different time from
the first. Its cancellation is only a marginal identity. -/

namespace R65.Stop
noncomputable section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {S M : Finset V} {r : V}

variable {Y₀ : Type} {A₀ : Flow V Y₀} {z : Y₀} {j : V}

namespace LastSlice

omit [Fintype V] in
theorem singles (hs : ∀ v ∈ S, v ∈ A₀.fresh z ↔ v ∉ M)
    (hr : r ∈ S) (hj : j ∈ S.erase r) (hm : r ∈ M)
    (d p : V → ℚ) (C s d₁ d₂ : ℚ) :
    A₀.late r j ((S.erase r).erase j) p d C d₁ d₂ s z =
      ∑ v ∈ S \ M, p v := by
  have he : r ∉ A₀.fresh z := fun h => (hs _ hr).mp h hm
  have h0 (v : V) (hv : v ∈ (S.erase r).erase j) :
      A₀.cross v r (p v) (d v) z = if v ∉ M then p v else 0 := by
    have hu := hs _ (mem_erase.mp (mem_erase.mp hv).2).2
    by_cases hy : v ∈ M <;> simp [Flow.cross,mark,he,hu,hy]
  have h1 : mark (j ∈ A₀.fresh z) = mark (j ∉ M) := congrArg mark (propext
    (hs _ (mem_erase.mp hj).2))
  have h2 : S \ M = S.filter fun v => v ∉ M := by ext v;simp
  rw [Flow.late,sum_congr rfl h0,h1,h2,sum_filter,
    ← add_sum_erase S (fun v => if v ∉ M then p v else 0) hr,
    ← add_sum_erase _ _ hj]
  by_cases h : j ∈ M <;> simp [mark,h,he,hm,add_comm]

omit [Fintype V] in
theorem buy (hs : ∀ v ∈ S, v ∈ A₀.fresh z ↔ v ∉ M)
    (hr : r ∈ S) (hj : j ∈ S.erase r) (hm : r ∉ M)
    (d p : V → ℚ) (C s b : ℚ) :
    A₀.late r j ((S.erase r).erase j) p d C (p r-p j) (p j-b) s z =
      C - (∑ v ∈ S ∩ M, if v=j then p j else d v) -
      s*(p r - if j ∈ M then p j else b) := by
  have he := (hs _ hr).mpr hm
  have h0 (v : V) (hv : v ∈ (S.erase r).erase j) :
      A₀.cross v r (p v) (d v) z =
      -(if v ∈ M then (if v=j then p j else d v) else 0) := by
    have hu := hs _ (mem_erase.mp (mem_erase.mp hv).2).2
    by_cases hy : v ∈ M <;> simp [Flow.cross,mark,he,hu,hy,(mem_erase.mp hv).1]
  have h1 : mark (j ∈ A₀.fresh z) = mark (j ∉ M) := congrArg mark (propext
    (hs _ (mem_erase.mp hj).2))
  let f := fun v => if v ∈ M then (if v=j then p j else d v) else 0
  have h2 : (∑ v ∈ S ∩ M, if v=j then p j else d v) =
      f r + (f j + (∑ v ∈ (S.erase r).erase j, f v)) := by
    rw [add_sum_erase _ _ hj,add_sum_erase _ _ hr]
    exact (sum_ite_mem S M (fun v => if v=j then p j else d v)).symm
  rw [Flow.late,sum_congr rfl h0,sum_neg_distrib,mark_and,h1,h2,mark_yes he]
  by_cases h : j ∈ M <;> simp only [f,hm,h,mark,not_true_eq_false,not_false_eq_true,
    ite_true,ite_false] <;> ring

end LastSlice

end
end R65.Stop

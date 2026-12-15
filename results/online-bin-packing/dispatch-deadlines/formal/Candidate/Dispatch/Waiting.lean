import Candidate.Dispatch.FirstFit
import EF.Invariants

/-! For rules required to wait, there is no freedom in the departure
dates. Capacity tests and time cuts in the existing greedy proofs are
therefore tests on the actual dated shipments. -/
namespace OBP.Dispatch
open Multiset
variable {s : Schedule} {xs : List Item} {η : ℝ}

theorem due_unique {b : Trip} (ne : b.goods ≠ 0) (safe : Safe b)
    (due : ∃ y ∈ b.goods, b.time = y.d) : dated b.goods = b := by
  obtain ⟨y,hy,ey⟩ := due
  obtain ⟨⟨z,hz,ez⟩,least⟩ := deadline_spec ne
  have eq : deadline b.goods = b.time :=
    le_antisymm ((least y hy).trans ey.ge) ((safe.2 z hz).2.trans ez.ge)
  unfold dated
  rw [eq]

theorem wait_unique (h : Complete xs s) (due : Due s) : wait (records s) = s := by
  rw [records,wait,List.reverse_reverse,loads,List.map_map]
  apply Eq.trans (b := s.map id) _ (by simp)
  apply List.map_congr_left
  intro b hb
  exact due_unique (h.2 b hb).1 (h.2 b hb).2 (due b hb)

theorem Agrees.dates {A : Rule η} {P : Param.Policy η} (e : Agrees A P)
    (h : Param.Input η xs) (hd : Due (A.plan xs h)) :
    (Realize.waiting P).plan xs h = A.plan xs h := by
  change wait (P.run xs) = _
  rw [← e xs h,wait_unique (A.valid xs h) hd]

/-- At the cut after all arrivals at t and before departures, the bin
has received at least one item and its waiting departure has not passed. -/
theorem present_iff {b : Trip} {t : ℝ} (good : Safe b)
    (due : ∃ y ∈ b.goods, b.time = y.d) :
    ((∃ x ∈ b.goods, x.a ≤ t) ∧ t ≤ b.time) ↔ EF.Here b.goods t := by
  obtain ⟨y,hy,ey⟩ := due
  exact ⟨fun h => ⟨h.1,fun z hz => h.2.trans (good.2 z hz).2⟩,
    fun h => ⟨h.1,(h.2 y hy).trans ey.ge⟩⟩

end OBP.Dispatch

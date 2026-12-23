module

public import OFT.History

/-! Existence of a complete schedule is a theorem about any sound
rule. In particular termination, grid preservation and legality are
not arguments of the final scheduling theorems. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι}
  {R : Rule ι} {A : Run ι} {y : ι → ℝ → ℝ}

structure Executes (I : Instance ι) (R : Rule ι) (A : Run ι) : Prop where
  feasible : Feasible I.r I.p A
  grid : I.Grid → A.OnGrid
  reach : ∀ t, 0 ≤ t → Reach I R (atTime A.y t)
  follows : Stable I R → ∀ t, 0 ≤ t → Follows I R A.y t

theorem Executes.legal (h : Executes I R A) {slot : Bool} (hg : slot = true → I.Grid) :
    Legal slot I.r I.p A := ⟨h.feasible,fun e => h.feasible.slots (h.grid (hg e))⟩

theorem live_eq {r p : ι → ℝ} (ha : Feasible r p A) (t : ℝ) (i : ι) :
    t < A.C i ↔ A.y i t < p i := by
  rw [←not_le,←ha.hits i t]
  exact ⟨lt_of_le_of_ne (ha.upper i t),fun h => h.ne⟩

theorem Instance.jobs_eq (ha : Feasible I.r I.p A) (t : ℝ) :
    A.jobs I.r t = I.live (atTime A.y t) := by
  ext i;simp [live_eq ha,atTime]

omit [Fintype ι] in
theorem Rule.Sound.rest (hr : R.Sound) {b : Board ι} (he : b.live = ∅) : R b = none := by
  cases e : R b with
  | none => rfl
  | some i =>
    have h := (hr b).2 i e
    simp [he] at h

namespace History
variable (h : History I R s y)
include h

theorem run (hr : R.Sound) (hd : I.Done s) :
    ∃ A, Executes I R A ∧ A.y = y := by
  have hh (i) := h.hits i (hd i)
  choose c hc using hh
  let A : Run ι := ⟨y,c⟩
  have hf : Feasible I.r I.p A := by
    refine ⟨I.rn,I.pp,h.start,h.mono,?_,?_,hc⟩
    · intro i t
      rcases le_total t s.t with ht|ht
      · exact (h.mono i ht).trans_eq ((h.frozen _ _ le_rfl).trans (hd i))
      · exact ((h.frozen _ _ ht).trans (hd i)).le
    · intro t w he
      refine (h.cap t w he).trans ?_
      rw [min_def,min_def];split_ifs <;> linarith
  have hend {t : ℝ} (ht : s.t ≤ t) : I.live (atTime y t) = ∅ := by
    ext i
    simp [atTime,h.frozen _ t ht,hd i]
  have h0 : R (I.board s) = none := by
    apply hr.rest
    ext i
    simp [hd i]
  refine ⟨A,⟨hf,fun hg => (h.grid hg).2,?_,?_⟩,rfl⟩
  · intro t ht
    rcases le_or_gt t s.t with h'|h'
    · exact h.observation t ht h'
    have he : I.live s = ∅ := (hr _).1 h0
    have step : I.Step s none t := by
      refine ⟨h.reached.ok,h',?_,fun _ => he,by simp⟩
      intro i hi
      exact False.elim ((I.pp i).ne ((h.reached.ok.start i hi.le).symm.trans (hd i)))
    have eq : atTime y t = s.next none t :=
      atTime_eq (fun i => by simp [State.next,h.frozen i _ h'.le]) rfl
    change Reach I R (atTime y t)
    rw [eq]
    exact Reach.more h.reached step h0
  · intro st t ht
    rcases lt_or_ge t s.t with ht'|ht'
    · exact h.acts st _ ht ht'
    refine ⟨t+1,by linarith,?_⟩
    intro i v htv _
    have he : R (I.board (atTime A.y t)) = none := hr.rest (hend ht')
    rw [he,inc_none,add_zero]
    exact (h.frozen i _ (ht'.trans htv)).trans (h.frozen i _ ht').symm

theorem finish (hr : R.Sound) (hd : I.Done s) : ∃ A, Executes I R A := by
  obtain ⟨A,ha,_⟩ := h.run hr hd
  exact ⟨A,ha⟩

omit h in
theorem complete {s : State ι} {y : ι → ℝ → ℝ} (h : History I R s y) (hr : R.Sound) : ∃ A, Executes I R A := by
  by_cases hd : I.Done s
  · exact h.finish hr hd
  obtain ⟨u,step,e⟩ := Instance.next_event h.reached.ok hr hd
  exact History.complete (h.more step e rfl) hr
termination_by I.fuel s
decreasing_by exact step.decrease e

end History

theorem execute (I : Instance ι) (hr : R.Sound) : ∃ A, Executes I R A :=
  (history_start I R).complete hr

def schedule (I : Instance ι) {R : Rule ι} (hr : R.Sound) : Run ι := (execute I hr).choose

theorem runs (I : Instance ι) {R : Rule ι} (hr : R.Sound) : Executes I R (schedule I hr) :=
  (execute I hr).choose_spec

end OFT

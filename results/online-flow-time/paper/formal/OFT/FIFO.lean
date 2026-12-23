module

public import OFT.Aligned
public import OFT.Waiting

/-! Noninterrupting FIFO, ordered by release time and then job ID. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

def orderKey (x : ℝ) (i : ℕ) : ℝ ×ₗ ℕ := toLex (x,i)
def fifo : Rule ℕ := fun b =>
  if h : b.live.Nonempty then
    some (b.live.exists_min_image (fun i => orderKey (b.r i) i) h).choose
  else none

theorem fifo_spec (b : Board ℕ) :
    (fifo b = none → b.live = ∅) ∧ ∀ i, fifo b = some i → i ∈ b.live ∧
      ∀ j ∈ b.live, orderKey (b.r i) i ≤ orderKey (b.r j) j := by
  unfold fifo
  split
  · rename_i h
    refine ⟨by simp,?_⟩
    intro i he;obtain rfl := Option.some.inj he
    exact (b.live.exists_min_image (fun i => orderKey (b.r i) i) h).choose_spec
  · rename_i h;simp [not_nonempty_iff_eq_empty.mp h]

theorem fifo_sound : fifo.Sound := fun b => ⟨(fifo_spec b).1,fun _ h => ((fifo_spec b).2 _ h).1⟩

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι}
  {f : ι ↪ ℕ} {i j : ι} {A B : Run ι}

theorem fifo_priority (ha : pull fifo f (I.board s) = some i) (hj : j ∈ I.live s) :
    orderKey (I.r i) (f i) ≤ orderKey (I.r j) (f j) := by
  have he := pull_eq fifo_sound (I.board s) f
  rw [ha,Option.map_some] at he
  have hi := (pull_sound fifo_sound f _).2 i ha
  have h := ((fifo_spec _).2 (f i) he.symm).2 (f j) ((mem_map' f).mpr (show j ∈ (I.board s).live from hj))
  rwa [Board.name_r f hi,Board.name_r f (show j ∈ (I.board s).live from hj),
    Instance.r_at hi,Instance.r_at hj] at h

theorem fifo_select (hi : i ∈ I.live s)
    (h : ∀ j ∈ I.live s, orderKey (I.r i) (f i) ≤ orderKey (I.r j) (f j)) :
    pull fifo f (I.board s) = some i := by
  cases he : pull fifo f (I.board s) with
  | none =>
    have he' : I.live s = ∅ := (pull_sound fifo_sound f _).1 he
    simp [he'] at hi
  | some j =>
    have hj := (pull_sound fifo_sound f _).2 j he
    have hh := (fifo_priority he hi).antisymm (h j hj)
    have hn : f j = f i := congrArg Prod.snd (toLex.injective hh)
    rw [f.injective hn]

theorem fifo_stable (I : Instance ι) (f : ι ↪ ℕ) : Stable I (pull fifo f) := by
  intro s a u v e hr hv hu
  have hl := (e.between hv hu).1
  cases a with
  | none => exact (pull_sound fifo_sound f).rest (hl.trans (e.idle rfl))
  | some i =>
    apply fifo_select
    · rw [hl];exact e.active rfl
    intro j hj
    rw [hl] at hj
    exact fifo_priority hr hj

theorem fifo_continues (hr : Reach I (pull fifo f) s) (hi : i ∈ I.live s) (hx : 0 < s.x i) :
    pull fifo f (I.board s) = some i := by
  induction hr with
  | init => exact False.elim (lt_irrefl _ hx)
  | @more s a u _ e ha ih =>
    have hold : i ∈ I.live s := by
      by_contra hn
      exact hx.ne (e.newly_live hi hn).2.symm
    have he : a = some i := by
      by_contra hn
      have he := (e.persists hold hn).2.2
      exact hn (ha.symm.trans (ih hold (hx.trans_eq he)))
    rw [he] at ha
    apply fifo_select hi
    intro j hj
    by_cases hj' : j ∈ I.live s
    · exact fifo_priority ha hj'
    have hn := e.newly_live hj hj'
    exact Prod.Lex.le_iff.mpr (Or.inl (((Instance.mem_live.mp hold).1.trans_lt e.lt).trans_eq hn.1))

def fifoRun (I : Instance ι) (f : ι ↪ ℕ) := schedule I (pull_sound fifo_sound f)

theorem fifo_exec (I : Instance ι) (f : ι ↪ ℕ) : Executes I (pull fifo f) (fifoRun I f) := runs _ _

theorem fifo_unstarted (ha : Executes I (pull fifo f) A) {v : ℝ} (hi : i ∈ A.jobs I.r v)
    (he : pull fifo f (I.board (atTime A.y v)) ≠ some i) : A.y i v = 0 := by
  have hv := (I.rn i).trans (Run.mem_jobs.mp hi).1
  rw [Instance.jobs_eq ha.feasible] at hi
  exact le_antisymm (le_of_not_gt fun hx => he (fifo_continues (ha.reach v hv) hi hx))
    (ha.feasible.nn _ _)

end OFT

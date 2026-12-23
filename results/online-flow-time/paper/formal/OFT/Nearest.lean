module

public import OFT.Dominance

/-! Visible rule: run a job with the least residual distance to the
current operation end. In the one-operation instance this is SRPT. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical
variable {ι : Type}

def nearest : Rule ι := fun b =>
  if h : b.live.Nonempty then
    some (b.live.exists_min_image (fun i => (b.op i).stop - b.x i) h).choose
  else none

theorem nearest_spec (b : Board ι) :
    (nearest b = none → b.live = ∅) ∧ ∀ i, nearest b = some i → i ∈ b.live ∧
      ∀ j ∈ b.live, (b.op i).stop - b.x i ≤ (b.op j).stop - b.x j := by
  unfold nearest;split
  · rename_i h
    refine ⟨by simp,?_⟩
    intro i he;obtain rfl := Option.some.inj he
    exact (b.live.exists_min_image (fun i => (b.op i).stop-b.x i) h).choose_spec
  · rename_i h;simp [not_nonempty_iff_eq_empty.mp h]

theorem nearest_sound : Rule.Sound (nearest (ι:=ι)) :=
  fun b => ⟨(nearest_spec b).1,fun i h => ((nearest_spec b).2 i h).1⟩

variable [Fintype ι] {I : Instance ι} {s : State ι} {y : ι}

theorem nearest_min (h : nearest (I.board s) = some y) {i : ι} (hi : i ∈ I.live s) :
    ((I.board s).op y).stop - s.x y ≤ ((I.board s).op i).stop - s.x i := by
  obtain ⟨hy,hm⟩ := (nearest_spec _).2 y h
  have he := hm i hi
  rw [Instance.x_at hy,Instance.x_at hi] at he;exact he

theorem nearest_stable (I : Instance ι) : Stable I nearest := by
  intro s a u v e ha hv hu
  have hl := (e.between hv hu).1
  cases a with
  | none => exact nearest_sound.rest (hl.trans (e.idle rfl))
  | some i =>
    have hn : i ∈ I.live (s.next (some i) v) := hl.symm ▸ e.active rfl
    cases he : nearest (I.board (s.next (some i) v)) with
    | none =>
      have hh := (nearest_spec _).1 he
      rw [Instance.board_live] at hh
      simp [hh] at hn
    | some j =>
      by_cases hh : j=i
      · rw [hh]
      have hj : j ∈ I.live s := hl ▸ (nearest_sound _).2 j he
      have h := nearest_min he hn
      rw [(e.between hv hu).2.1] at h
      simp only [State.next,inc_same,inc_miss (by simp [Ne.symm hh] : some i ≠ some j)] at h
      linarith [nearest_min ha hj]

def closeRun (I : Instance ι) := schedule I nearest_sound

theorem close_exec (I : Instance ι) : Executes I nearest (closeRun I) := runs _ _

theorem close_causal (I J : Instance ι) (t : ℝ)
    (hs : SameSignals I J (closeRun I) (closeRun J) t) :
    ∀ i, (closeRun I).y i t = (closeRun J).y i t :=
  causal (close_exec _) (close_exec _) (nearest_stable I) (nearest_stable J) hs

end OFT

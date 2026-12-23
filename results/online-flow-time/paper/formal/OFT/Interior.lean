module

public import OFT.Pile

/-! No new information is disclosed in a strict event interior.
Positive service turns exactly the selected job into a stack job. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

theorem Cursor.Fits.at_zero {a : Cursor} {g : Gaps} (p : Positive g) (h : a.Fits g 0) :
    ¬a.Started 0 := by
  have hp := (p.prefix h.exposed).of_append
  exact fun e => e.elim (fun h' => h'.not_ge hp.sum_nonneg)
    (fun h' => h.lo.not_gt (hp.sum_pos h'.1))

namespace Instance

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι}
  {a : Option ι} {u v : ℝ} {i j : ι}

abbrev stack (I : Instance ι) (s : State ι) := (I.board s).pile

@[simp] theorem mem_P : i ∈ (I.stack s).P ↔ i ∈ I.live s ∧ ((I.board s).op i).Started (s.x i) := by
  rw [Board.mem_P,board_live]
  exact and_congr_right (fun h => by rw [x_at h])

@[simp] theorem mem_Q : i ∈ (I.stack s).Q ↔ i ∈ I.live s ∧ ¬ ((I.board s).op i).Started (s.x i) := by
  rw [Board.mem_Q,board_live]
  exact and_congr_right (fun h => by rw [x_at h])

@[simp] theorem stack_active (I : Instance ι) (s : State ι) : (I.stack s).active = I.live s :=
  Board.active _

theorem OK.zero_Q (h : I.OK s) (hi : i ∈ I.live s) (hx : s.x i = 0) :
    i ∈ (I.stack s).Q := by
  have hf := h.fit hi
  rw [hx] at hf
  exact mem_Q.mpr ⟨hi,by rw [hx]; exact hf.at_zero (I.pos i)⟩

namespace Step
variable (e : I.Step s a u)
include e

theorem between (hv : s.t < v) (hu : v < u) :
    I.live (s.next a v) = I.live s ∧
    (I.board (s.next a v)).op = (I.board s).op ∧
    (I.board (s.next a v)).r = (I.board s).r := by
  have h := e.shorten hv hu.le
  have hi (j : ι) (hj : j ∈ I.live s) :
      j ∈ I.live (s.next a v) ∧ (I.board (s.next a v)).op j = (I.board s).op j := by
    by_cases he : a = some j
    · have hf := e.ok.fit hj
      have hl : (s.next a v).x j < ((I.board s).op j).stop := by
        simp only [State.next,inc_hit he]
        linarith [(e.busy j he).2]
      have hl' : s.x j ≤ (s.next a v).x j := le_add_of_nonneg_right
        (inc_nn _ _ (sub_nonneg.mpr hv.le))
      have hj' : j ∈ I.live (s.next a v) :=
        mem_live.mpr ⟨(mem_live.mp hj).1.trans hv.le,hl.trans_le (hf.finish (I.pos j))⟩
      exact ⟨hj',by rw [op_at hj'];exact (hf.interior hl' hl).current_eq (I.pos j)⟩
    · exact ⟨(h.persists hj he).1,(h.persists hj he).2.1⟩
  have hl : I.live (s.next a v) = I.live s := by
    ext j
    refine ⟨fun hj => by_contra fun hn => ?_,fun hj => (hi j hj).1⟩
    have hr := (h.newly_live hj hn).1
    exact hu.not_ge ((e.releases j (hv.trans_eq hr)).trans_eq hr.symm)
  refine ⟨hl,funext fun j => ?_,funext fun j => ?_⟩
  · by_cases hj : j ∈ I.live s
    · exact (hi j hj).2
    · rw [(no_service _ _ (show j ∉ I.live (s.next a v) by rwa [hl])).1,
        (no_service _ _ hj).1]
  · simp only [board,hl]

theorem inside (he : a = some i) (hv : s.t < v) (hu : v < u) :
    I.stack (s.next a v) = (I.stack s).press i := by
  obtain ⟨hl,ho,_⟩ := e.between hv hu
  have hi := e.active he
  have h' : ((I.board s).op i).Started ((s.next a v).x i) :=
    Or.inl ((e.ok.fit hi).lo.trans_lt (by
      simp only [State.next,inc_hit he]
      linarith))
  have hp : (I.stack (s.next a v)).P = ((I.stack s).press i).P := by
    ext j
    rw [mem_P,hl,ho,Pile.mem_press_P,mem_P]
    by_cases hh : j = i
    · subst j;simp [hi,h']
    · simp only [hh,false_or]
      exact and_congr_right (fun hj => by
        rw [(e.shorten hv hu.le |>.persists hj (by rw [he];simp [Ne.symm hh])).2.2])
  have hq : (I.stack (s.next a v)).Q = ((I.stack s).press i).Q := by
    ext j
    rw [mem_Q,hl,ho,Pile.mem_press_Q,mem_Q]
    by_cases hh : j = i
    · subst j;simp [h']
    · simp only [hh,ne_eq,not_false_eq_true,true_and]
      exact and_congr_right (fun hj => by
        rw [(e.shorten hv hu.le |>.persists hj (by rw [he];simp [Ne.symm hh])).2.2])
  have hc : (I.stack (s.next a v)).c = ((I.stack s).press i).c := by
    funext j
    change ((I.board (s.next a v)).op j).cls = ((I.board s).op j).cls
    rw [ho]
  exact Pile.mk.injEq .. |>.mpr ⟨hp,hq,hc⟩

end Step
end Instance

theorem stack_stable {ι : Type} [Fintype ι] (I : Instance ι) (β : ℕ) :
    Stable I (stackRule β) := by
  intro s a u v e hr hv hu
  cases a with
  | none =>
    exact (dispatch β).sound.rest ((e.between hv hu).1.trans (e.idle rfl))
  | some i =>
    have hh := (dispatch β).2 _ i hr
    change (I.stack (s.next (some i) v)).pick β = some i
    rw [e.inside rfl hv hu]
    cases h : ((I.stack s).press i).pick β with
    | none =>
      have hm := (((I.stack s).press i).pick_spec β).1 h
      rw [hh.live] at hm
      exact False.elim (notMem_empty _ (hm ▸ hh.mem))
    | some j => exact congrArg some (hh.continue (Board.apart _) h hr).symm

end OFT

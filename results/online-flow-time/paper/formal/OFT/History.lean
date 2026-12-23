module

public import OFT.Path

/-! Extend a recorded schedule by exactly one event interval. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
variable {ι : Type} [Fintype ι]

theorem clip_piece {s u : ℝ} (hu : s ≤ u) (t : ℝ) :
    piece s (u-s) t = min t u - min t s := by
  unfold piece; simp only [min_def,max_def];split_ifs <;> linarith

theorem inc_le (a : Option ι) {x y : ℝ} (h : x ≤ y) :
    ∑ i, (inc a y i - inc a x i) ≤ y-x := by
  cases a with
  | none => simpa using sub_nonneg.mpr h
  | some j => rw [sum_sub_distrib,inc_sum,inc_sum]

variable {I : Instance ι} {s : State ι} {R : Rule ι} {a : Option ι}
  {u : ℝ} {y : ι → ℝ → ℝ}

namespace History
variable (h : History I R s y) (e : I.Step s a u)
include h e

theorem next_cap (t w : ℝ) (ht : t ≤ w) :
    ∑ i, (s.extend a u y i w - s.extend a u y i t) ≤ min w u - min t u := by
  have hi := inc_le a (piece.mono s.t (u-s.t) ht)
  have h1 := h.cap t w ht
  simp only [State.extend,add_sub_add_comm,sum_add_distrib]
  apply (add_le_add h1 hi).trans
  rw [clip_piece e.lt.le,clip_piece e.lt.le]
  exact le_of_eq (by ring)

theorem next_hits (i : ι) (hi : (s.next a u).x i = I.p i) :
    ∃ c, ∀ t, s.extend a u y i t = I.p i ↔ c ≤ t := by
  by_cases ha : a = some i
  · refine ⟨u,fun t => ⟨?_,fun ht => (State.finish h a e.lt.le ht i).trans hi⟩⟩
    intro he
    by_contra! ht
    rcases le_total t s.t with hl|hl
    · rw [State.past e.lt.le a hl] at he
      exact (Instance.mem_live.mp (e.active ha)).2.not_ge
        (he.ge.trans ((h.mono i hl).trans_eq (h.frozen i s.t le_rfl)))
    · rw [State.during h a hl ht.le,inc_hit ha] at he
      simp only [State.next,inc_hit ha] at hi
      linarith
  · simp only [State.next,inc_miss ha,add_zero] at hi
    simpa only [State.extend,inc_miss ha,add_zero] using h.hits i hi

theorem next_acts (hr : R (I.board s) = a) (hst : Stable I R)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t < u) : Follows I R (s.extend a u y) t := by
  rcases lt_or_ge t s.t with hlt | hge
  · obtain ⟨w,hw,ha⟩ := h.acts hst _ ht hlt
    refine ⟨min s.t w,lt_min hlt hw,?_⟩
    intro i v htv hv
    rw [State.at_past e.lt.le a hlt.le,State.past e.lt.le a hlt.le,
      State.past e.lt.le a (hv.trans (min_le_left ..))]
    exact ha i v htv (hv.trans (min_le_right ..))
  have hr' : R (I.board (s.next a t)) = a := by
    rcases hge.eq_or_lt with he|hl
    · rwa [←he,State.next_here]
    · exact hst e hr hl ht'
  refine ⟨u,ht',?_⟩
  intro i v htv hv
  rw [State.at_during h a hge ht'.le,hr',State.during h a hge ht'.le,
    State.during h a (hge.trans htv) hv]
  unfold inc; split <;> ring

theorem more (he : I.Edge s a u) (hr : R (I.board s) = a) :
    History I R (s.next a u) (s.extend a u y) := by
  refine ⟨Reach.more h.reached e hr,fun i t ht => State.finish h _ e.lt.le ht i,
    ?_,?_,h.next_cap e,h.next_hits e,?_,?_,h.next_acts e hr⟩
  · intro i t ht
    by_cases ha : a = some i
    · have hi := (Instance.mem_live.mp (e.active ha)).1
      rw [State.past e.lt.le a (ht.trans hi),h.start _ _ ht]
    · simp only [State.extend,h.start _ _ ht,inc_miss ha,add_zero]
  · intro i t v htv
    exact add_le_add (h.mono _ htv) (inc_mono _ _ (piece.mono _ _ htv))
  · intro hg
    obtain ⟨hs,hy⟩ := h.grid hg
    have hs' := e.grid he hg hs
    refine ⟨hs',?_⟩
    intro i t ht
    by_cases ha : a = some i
    · rw [State.extend,inc_hit ha]
      exact (hy _ _ ht).add (piece.natural hs.1 (hs'.1.sub hs.1 e.lt.le) ht)
    · simp only [State.extend,inc_miss ha,add_zero];exact hy _ _ ht
  · intro t ht hu
    rcases le_or_gt t s.t with ht'|ht'
    · rw [State.at_past e.lt.le a ht']
      exact h.observation t ht ht'
    · change t ≤ u at hu
      rw [State.at_during h a ht'.le hu]
      exact Reach.more h.reached (e.shorten ht' hu) hr

end History
end OFT

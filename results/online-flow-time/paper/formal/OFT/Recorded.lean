module

public import OFT.LastHigh
public import OFT.SRPT

/-! Literal forms of Lemmas 1–3 for the recorded segments of every
stack path. For a non-event observation, waiting heights strictly
exceed the auxiliary floor. The statements below for k above that
floor also retain the endpoint promotion exception. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι} {B : Run ι}
  {k lo : ℤ} {β : ℕ} {Λ : ℝ} {i j y : ι} {q : Notes ι}

theorem Traced.record (ht : Traced I β lo s q) (hb : 2 ≤ β) (bot : I.Bottom lo)
    (hn : 0 ≤ Λ) (hw : ∀ i, Allowance (I.g i) Λ) (b : Feasible I.r I.p B) :
    Recorded I B β Λ lo s q := by
  induction ht with
  | init =>
    refine recorded_fresh I.start_ok hn (Instance.empty_account I.start_ok hn bot
      (fun _ => mul_nonneg hn (dy_pos _).le) (fun _ _ => rfl)
      (fun _ _ => ⟨rfl,rfl⟩) (fun i => (b.init i).le)) ?_
    intro i hi
    exact ⟨(I.rn _).antisymm (Instance.mem_live.mp hi).1,rfl,rfl⟩
  | @idle s q u _ e ih =>
    refine recorded_fresh e.next_ok hn (e.idle_account b hn ih.account bot) ?_
    intro i hi
    obtain ⟨he,hx⟩ := e.newly_live hi (by rw [e.idle rfl];simp)
    exact ⟨he,hx,ih.account.later _ (e.lt.trans_eq he)⟩
  | @busy s q y u _ e m ih =>
    have a := ih.account
    have h := e.shift
    refine ⟨h.account b hn hw a m hb bot,?_,?_⟩
    · exact (ih.stored.push a.regular m).keep h.stillP (fun i hi => (h.wait _ hi).1)
        h.stillC (fun i hi => (Instance.mark_wait hi).ge)
    · intro k hk
      simp only [Notes.update]
      split
      · rename_i hc;exact e.reset_cut a m hb hn hk hc
      · rename_i hc;exact e.keep_cut a hn hw hk (lt_of_not_ge hc) (ih.cuts k hk)

theorem Traced.paper (ht : Traced I β lo s q) (hb : 2 ≤ β) (bot : I.Bottom lo) :
    Recorded I (srpt I) β I.Lambda lo s q :=
  ht.record hb bot (le_min I.rhoI_nn (by positivity))
    (fun i => ((I.prefixes i).allow I.rhoI_nn).inter ((I.chunks i).allow (I.pos i))) (srpt_feasible I)

theorem Traced.L1 (ht : Traced I β lo s q) (hb : 2 ≤ β) (bot : I.Bottom lo)
    (m : (I.stack s).Move β y)
    (hi : i ∈ I.live s) (hl : (I.stack s).c i < (I.stack s).c y) :
    let w := (I.stack s).press y
    let orig := (I.stack s).stamp q.origin y
    ∃ z ∈ w.P, w.c y < w.c z ∧ (∀ j ∈ w.P, j ≠ y → w.c z ≤ w.c j) ∧
      orig z ⊆ w.Q ∧ (w.Q \ orig z).card ≤ 1 := by
  have a := ht.paper hb bot
  have r := a.account.regular
  have he : i ∈ ((I.stack s).press y).active := by rw [m.live,Instance.stack_active];exact hi
  exact (a.stored.push r m).L1 (r.pressed m) hb m.top (m.pressure he hl) he hl

theorem Traced.L2 (ht : Traced I β lo s q) (hb : 2 ≤ β) (bot : I.Bottom lo)
    (hk : lo < k) (hj : j ∈ (I.stack s).Q) (hw : q.h j = k) :
    (q.last k).witness I k :=
  (((ht.paper hb bot).cuts k hk).tight j hj hw).1

/-- The exceptional count here is for all waiting jobs. Restricting
to U can only decrease it. -/
theorem Traced.L3 (ht : Traced I β lo s q) (hb : 2 ≤ β) (bot : I.Bottom lo)
    (hk : lo < k) :
    let d := q.last k
    d.W I s ≤ I.Lambda * dy k ∧ (d.exceptions I s q.h k).card ≤ 2 ∧
    (∀ j ∈ (I.stack s).Q, q.h j = k → d.W I s = 0 ∧ (d.exceptions I s q.h k).card ≤ 1) := by
  have a := ht.paper hb bot
  have h := a.cuts k hk
  have he := a.account.safe k hk
  exact ⟨h.upper,(card_le_card h.fewer).trans he.two,fun j hj hw =>
    ⟨(h.tight j hj hw).2,(card_le_card h.fewer).trans (he.sharp j hj hw).2.2⟩⟩

theorem interior_mark {u v : ℝ} (e : I.Step s (some y) u)
    (hv : s.t < v) (hu : v < u) (bot : I.Bottom lo) (q : Notes ι)
    (hi : i ∈ (I.stack (s.next (some y) v)).Q) :
    lo < (q.update lo I s y v).h i := by
  rw [e.inside rfl hv hu] at hi
  change lo < I.mark s lo q.h y i
  rw [Instance.mark_wait hi,Pile.boost]
  exact lt_min (bot _ e.ok i (Instance.mem_Q.mp (Pile.mem_press_Q.mp hi).2).1)
    ((bot _ e.ok y (e.active rfl)).trans_le (le_max_right ..))

/-- With an observation strictly inside the final segment the cut
conclusion has no restriction on the integer level. -/
theorem Traced.interior_L3 {u v : ℝ} (ht : Traced I β lo s q) (hb : 2 ≤ β)
    (bot : I.Bottom lo) (e : I.Step s (some y) u) (m : (I.stack s).Move β y)
    (hv : s.t < v) (hu : v < u) (k : ℤ) :
    let q' := q.update lo I s y v
    let s' := s.next (some y) v
    let d := q'.last k
    d.W I s' ≤ I.Lambda * dy k ∧ (d.exceptions I s' q'.h k).card ≤ 2 ∧
    (∀ j ∈ (I.stack s').Q, q'.h j = k →
      d.witness I k ∧ d.W I s' = 0 ∧ (d.exceptions I s' q'.h k).card ≤ 1) := by
  intro q' s' d
  have ht' : Traced I β lo s' q' := ht.busy (e.shorten hv hu.le) m
  have hm (j : ι) (hj : j ∈ (I.stack s').Q) : lo < q'.h j :=
    interior_mark e hv hu bot q hj
  rcases lt_or_ge lo k with hk|hk
  · have hh := ht'.L3 hb bot hk
    exact ⟨hh.1,hh.2.1,fun j hj h' => ⟨ht'.L2 hb bot hk hj h',hh.2.2 j hj h'⟩⟩
  have hc := hk.trans (bot _ e.ok _ (e.active rfl)).le
  have he : d.stop = s' := by simp only [d,q',Notes.update,ite_eq_left hc,s']
  have hz : d.W I s' = 0 := by simp [Last.W,he]
  have hf : d.exceptions I s' q'.h k = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro j hj
    obtain ⟨hj,hl,_⟩ := mem_filter.mp hj
    exact hl.not_ge (hk.trans (hm j hj).le)
  have hn : 0 ≤ I.Lambda := le_min I.rhoI_nn (by positivity)
  exact ⟨hz.le.trans (mul_nonneg hn (dy_pos _).le),by rw [hf];simp,
    fun j hj h' => False.elim ((hm j hj).not_ge (h'.le.trans hk))⟩

end OFT

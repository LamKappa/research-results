module

public import OFT.Cuts

/-! Exact old-work accounting from the original release labels. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι} {B : Run ι}
  {k lo : ℤ} {β : ℕ} {Λ u : ℝ} {y : ι} {h l : ι → ℤ} {d : Last ι}

namespace Instance.Step
variable (e : I.Step s (some y) u)
include e

theorem reset_cut (a : Account I B β Λ lo s (I.stack s) h l)
    (m : (I.stack s).Move β y) (hb : 2 ≤ β) (hn : 0 ≤ Λ)
    (hl : lo < k) (hc : k ≤ (I.stack s).c y) :
    (Last.mk (s.next (some y) u) (some (s,y))).Correct I (s.next (some y) u)
      (I.mark s lo h y) (I.bump s l y) Λ k := by
  refine ⟨le_rfl,?_,(Last.current ..).le.trans (mul_nonneg hn (dy_pos _).le),
    fun i _ => (Last.current ..).le.trans (e.next_ok.nn _),?_⟩
  · intro i _
    constructor
    · intro hi; exact (Shift.from_old a hl hi).trans_lt e.lt
    · intro hi
      have hr : I.r i ≤ s.t := le_of_not_gt fun he => hi.not_ge (e.releases _ he)
      rw [bump,ite_eq_left hr]
      exact hc.trans (le_max_right ..)
  · intro j _ hj
    obtain ⟨hw,hh⟩ := mark_old hl hj
    refine ⟨⟨s,y,rfl,e,rfl,hc,?_⟩,Last.current ..⟩
    intro i hi
    exact hh.ge.trans (a.regular.witness hb m hw (hh.le.trans hc)
      (by rw [stack_active];exact hi))

theorem keep_cut (a : Account I B β Λ lo s (I.stack s) h l)
    (hn : 0 ≤ Λ) (hw : ∀ i, Allowance (I.g i) Λ)
    (hl : lo < k) (hc : (I.stack s).c y < k) (old : d.Correct I s h l Λ k) :
    d.Correct I (s.next (some y) u) (I.mark s lo h y) (I.bump s l y) Λ k := by
  have ho (hr : I.r y < d.stop.t) : OldLow (I.stack s) l k y :=
    ⟨(old.tag _ (e.active rfl)).mpr hr,by rw [stack_active];exact e.active rfl,hc⟩
  have hf (hr : I.r y < d.stop.t) :
      d.W I (s.next (some y) u) ≤ (s.next (some y) u).x y := by
    rw [Last.rise,ite_eq_left hr,State.next]
    simp only [inc_same]
    exact add_le_add (old.single _ (ho hr)) le_rfl
  refine ⟨old.prior.trans e.lt.le,?_,?_,?_,?_⟩
  · intro i hi
    have he : k ≤ I.bump s l y i ↔ k ≤ l i := by
      simpa only [not_lt] using not_congr (bump_small (l:=l) hc i)
    rw [he]
    by_cases hm : i ∈ I.live s
    · exact old.tag _ hm
    · have h := (e.newly_live hi hm).1
      have hr := e.lt.trans_eq h
      exact iff_of_false (by rw [a.later _ hr];exact hl.not_ge)
        (not_lt.mpr (old.prior.trans hr.le))
  · by_cases hy : I.r y < d.stop.t
    · exact (hf hy).trans (e.shift.paid hn hw hc)
    · rw [Last.rise,ite_eq_right hy,add_zero];exact old.upper
  · intro i hi
    have hm := e.shift.low_old a hl hc hi
    by_cases hy : I.r y < d.stop.t
    · have he := (a.safe _ hl).unique y i (ho hy) hm
      rw [he];exact hf hy
    · rw [Last.rise,ite_eq_right hy,add_zero]
      exact (old.single i hm).trans (le_add_of_nonneg_right (inc_nn _ _ (sub_nonneg.mpr e.lt.le)))
  · intro j _ hj
    obtain ⟨hr,hh⟩ := mark_old hl hj
    have hq := (Pile.mem_press_Q.mp hr).2
    have hh' : h j = k := by
      unfold Pile.boost at hh
      have hg := a.regular.height j hq
      omega
    obtain ⟨ht,hz⟩ := old.tight _ hq hh'
    have hy : ¬ I.r y < d.stop.t := fun h' => ((a.safe _ hl).sharp _ hq hh').2.1 y (ho h')
    exact ⟨ht,by rw [Last.rise,ite_eq_right hy,add_zero,hz]⟩

end Instance.Step

structure Recorded (I : Instance ι) (B : Run ι) (β : ℕ) (Λ : ℝ) (lo : ℤ)
    (s : State ι) (q : Notes ι) : Prop where
  account : Account I B β Λ lo s (I.stack s) q.h q.l
  stored : (I.stack s).Stored q.h β q.origin
  cuts : ∀ k, lo < k → (q.last k).Correct I s q.h q.l Λ k

theorem recorded_fresh (hs : I.OK s) (hn : 0 ≤ Λ) (a : Account I B β Λ lo s
    (I.stack s) (fun _ => lo) l)
    (h0 : ∀ i ∈ I.live s, s.t = I.r i ∧ s.x i = 0 ∧ l i = lo) :
    Recorded I B β Λ lo s (.fresh s lo l) := by
  refine ⟨a,?_,?_⟩
  · intro i hi
    have hm := (Instance.mem_P.mp hi).1
    exact False.elim (disjoint_left.mp a.regular.apart hi (hs.zero_Q hm (h0 i hm).2.1))
  · intro k hk
    refine ⟨le_rfl,?_,(Last.current ..).le.trans (mul_nonneg hn (dy_pos _).le),
      fun _ _ => (Last.current ..).le.trans (hs.nn _),fun _ _ e => False.elim (hk.ne e)⟩
    intro i hi
    obtain ⟨he,_,hl⟩ := h0 i hi
    change k ≤ l i ↔ I.r i < s.t
    rw [hl,he]
    exact iff_of_false hk.not_ge (lt_irrefl _)

end OFT

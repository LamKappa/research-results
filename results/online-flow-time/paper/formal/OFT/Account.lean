module

public import OFT.Low

/-! The two cut properties hold on every reachable path of the rule.
A completely idle interval starts a new waiting period, but tags of
jobs already finished online may be retained. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {I : Instance ι} {s v : State ι} {w : Pile ι}
  {B : Run ι} {h l : ι → ℤ} {k lo : ℤ} {β : ℕ} {Λ : ℝ} {i j y : ι}
  {R : Rule ι} {u : ℝ}

namespace Instance

theorem Shift.account (e : I.Shift s y v w) (b : Feasible I.r I.p B)
    (hn : 0 ≤ Λ) (hw : ∀ i, Allowance (I.g i) Λ)
    (a : Account I B β Λ lo s (I.stack s) h l)
    (m : (I.stack s).Move β y) (hb : 2 ≤ β) (bot : I.Bottom lo) :
    Account I B β Λ lo v w (I.mark s lo h y) (I.bump s l y) := by
  refine ⟨e.regular a.regular m bot,?_,?_,?_⟩
  · intro i
    by_cases he : i = y
    · subst i
      exact e.paid hn hw (by
        rw [bump,ite_eq_left (mem_live.mp e.chosen).1]
        omega)
    · rw [e.service,inc_miss (by simp [Ne.symm he]),add_zero]
      exact (a.cap i).trans (mul_le_mul_of_nonneg_left
        (dy_mono (add_le_add (bump_ge ..) le_rfl)) hn)
  · intro i hi
    have hr := e.dt.trans_lt hi
    rw [bump,ite_eq_right hr.not_ge,a.later _ hr]
  · intro k hl
    rcases le_or_gt k ((I.stack s).c y) with hc|hc
    · exact e.high b hn a m hb hl hc
    · exact e.low b hn hw a hl hc

theorem empty_account (hv : I.OK v) (hn : 0 ≤ Λ) (bot : I.Bottom lo)
    (hc : ∀ i, v.x i ≤ Λ * dy (l i + 1))
    (ht : ∀ i, v.t < I.r i → l i = lo)
    (hf : ∀ i ∈ I.live v, v.x i = 0 ∧ l i = lo)
    (hz : ∀ i, B.y i v.t ≤ v.x i) :
    Account I B β Λ lo v (I.stack v) (fun _ => lo) l := by
  have he (i : ι) (hi : i ∈ (I.stack v).P) : False := by
    have hm := (mem_P.mp hi).1
    exact disjoint_left.mp (Board.apart _) hi (hv.zero_Q hm (hf _ hm).1)
  refine ⟨⟨Board.apart _,fun i hi => False.elim (he i hi),
    fun i hi => (bot v hv i (mem_Q.mp hi).1).le,fun i hi => False.elim (he i hi)⟩,hc,ht,?_⟩
  intro k hk
  have he' (i : ι) (hi : i ∈ I.live v) (hh : k ≤ l i) : False :=
    hk.not_ge (hh.trans_eq (hf i hi).2)
  have hno (i : ι) (h : OldLow (I.stack v) l k i) : False :=
    he' _ ((stack_active I v) ▸ h.2.1) h.1
  refine ⟨(sum_nonpos fun i _ => sub_nonpos.mpr (hz i)).trans (mul_nonneg hn (dy_pos _).le),
    fun i _ hi => False.elim (hno i hi),fun i hi => False.elim (hno i hi),?_,
    fun _ _ e => False.elim (hk.ne e)⟩
  have hmiss : missed (I.stack v) (fun _ => lo) l k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    rcases mem_missed.mp hi with h|⟨h,hq,_⟩
    · exact hno i h
    · exact he' i (mem_Q.mp hq).1 h
  simp [hmiss]

theorem Step.idle_dom (e : I.Step s none u) (b : Feasible I.r I.p B) (i : ι) :
    B.y i u ≤ s.x i := by
  rcases le_or_gt (I.r i) s.t with h|h
  · have he : I.p i ≤ s.x i := le_of_not_gt fun hi =>
      notMem_empty i (e.idle rfl ▸ mem_live.mpr ⟨h,hi⟩)
    exact (b.upper i _).trans he
  · rw [b.start _ _ (e.releases _ h)]
    exact e.ok.nn _

theorem Step.idle_account (e : I.Step s none u) (b : Feasible I.r I.p B)
    (hn : 0 ≤ Λ) (a : Account I B β Λ lo s (I.stack s) h l) (bot : I.Bottom lo) :
    Account I B β Λ lo (s.next none u) (I.stack (s.next none u)) (fun _ => lo) l := by
  refine empty_account e.next_ok hn bot ?_ (fun i hi => a.later _ (e.lt.trans hi)) ?_ ?_
  · simpa [State.next] using a.cap
  · intro i hi
    have he := e.newly_live hi (by rw [e.idle rfl];simp)
    exact ⟨he.2,a.later _ (e.lt.trans_eq he.1)⟩
  · simpa [State.next] using e.idle_dom b

end Instance

theorem Reach.account (hr : Reach I R s) (b : Feasible I.r I.p B) (hn : 0 ≤ Λ)
    (hw : ∀ i, Allowance (I.g i) Λ)
    (pol : Dispatch R β) (hb : 2 ≤ β) (bot : I.Bottom lo) :
    ∃ h l, Account I B β Λ lo s (I.stack s) h l := by
  induction hr with
  | init =>
    exact ⟨fun _ => lo,fun _ => lo,Instance.empty_account I.start_ok hn bot
      (fun _ => mul_nonneg hn (dy_pos _).le) (fun _ _ => rfl)
      (fun _ _ => ⟨rfl,rfl⟩) (fun i => (b.init i).le)⟩
  | @more s a u _ e ha ih =>
    obtain ⟨h,l,hs⟩ := ih
    cases a with
    | none => exact ⟨_,_,e.idle_account b hn hs bot⟩
    | some y =>
      exact ⟨_,_,e.shift.account b hn hw hs (pol.2 _ _ ha) hb bot⟩

end OFT

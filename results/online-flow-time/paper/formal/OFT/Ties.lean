module

public import OFT.Sequential

/-! Arbitrary legal tie choices, including choices that depend on
history. The local conclusion holds path by path, hence also for
the shortest-active-operation convention of the quarter threshold. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι}
  {A B : Run ι} {β : ℕ} {R : Rule ι}

/-- This relation carries no tie-breaking function at all. -/
inductive StackPath (I : Instance ι) (β : ℕ) : State ι → Prop
  | init : StackPath I β (State.initial ι)
  | idle {s : State ι} {u : ℝ} (hp : StackPath I β s) (e : I.Step s none u) :
      StackPath I β (s.next none u)
  | run {s : State ι} {u : ℝ} {y : ι} (hp : StackPath I β s) (e : I.Step s (some y) u)
      (m : (I.stack s).Move β y) : StackPath I β (s.next (some y) u)

theorem Reach.stackPath (h : Reach I R s) (pol : Dispatch R β) : StackPath I β s := by
  induction h with
  | init => exact .init
  | @more s a u _ e he ih =>
    cases a with
    | none => exact .idle ih e
    | some y => exact .run ih e (pol.2 _ _ he)

theorem StackPath.data {lo : ℤ} (hr : StackPath I β s) (b : Feasible I.r I.p B)
    (hb : 2 ≤ β) (bot : I.Bottom lo) :
    I.OK s ∧ (∑ i, B.y i s.t ≤ ∑ i, s.x i) ∧
    ∃ h l, Account I B β I.Lambda lo s (I.stack s) h l := by
  have hw (i : ι) : Allowance (I.g i) I.Lambda :=
    ((I.prefixes i).allow I.rhoI_nn).inter ((I.chunks i).allow (I.pos i))
  have hn : 0 ≤ I.Lambda := le_min I.rhoI_nn (by positivity)
  induction hr with
  | init =>
    exact ⟨I.start_ok,by simp [State.initial,b.init],
      (Reach.init (I:=I) (R:=stackRule β)).account b hn hw (dispatch β) hb bot⟩
  | idle _ e ih =>
    obtain ⟨_,_,_,_,a⟩ := ih
    exact ⟨e.next_ok,by simpa [State.next] using sum_le_sum (s:=univ) fun i _ => e.idle_dom b i,
      _,_,e.idle_account b hn a bot⟩
  | @run s u y _ e m ih =>
    obtain ⟨_,hc,_,_,a⟩ := ih
    refine ⟨e.next_ok,?_,_,_,e.shift.account b hn hw a m hb bot⟩
    have hh := b.capacity s.t u e.lt.le
    rw [sum_sub_distrib] at hh
    simp only [State.next,sum_add_distrib,inc_sum]
    linarith

theorem StackPath.bound (hr : StackPath I β s) (b : Feasible I.r I.p B) (hb : 2 ≤ β) :
    ((I.live s).card:ℝ) ≤ 8*(β+1:ℝ)*(1+I.Lambda)*B.queue I.r s.t := by
  have hw (i : ι) : Allowance (I.g i) I.Lambda :=
    ((I.prefixes i).allow I.rhoI_nn).inter ((I.chunks i).allow (I.pos i))
  have hn : 0 ≤ I.Lambda := le_min I.rhoI_nn (by positivity)
  rcases (I.live s).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (B.queue_nonneg ..)
  obtain ⟨lo,bot⟩ := I.has_bottom
  obtain ⟨hs,hd,h,l,a⟩ := hr.data b hb bot
  have ho : (B.jobs I.r s.t).Nonempty := by
    by_contra h'
    have he' (i : ι) : i ∉ B.jobs I.r s.t := fun hi => h' ⟨i,hi⟩
    obtain ⟨i,hi⟩ := he
    obtain ⟨hi,hp⟩ := Instance.mem_live.mp hi
    have hf : B.C i ≤ s.t := le_of_not_gt fun ho => he' i (Run.mem_jobs.mpr ⟨hi,ho⟩)
    exact hd.not_gt (sum_lt_sum (fun j _ => hs.completed b (he' j))
      ⟨i,mem_univ _,hp.trans_eq ((b.hits _ _).mpr hf).symm⟩)
  obtain ⟨y,hm⟩ := (I.stack s).exists_move β (by rw [Instance.stack_active];exact he)
  have e := hs.snapshot hm
  have a' := e.account b hn hw a hm hb bot
  have hh (i : ι) (hi : i ∈ ((I.stack s).press y).Q) : lo < I.mark s lo h y i := by
    rw [Instance.mark_wait hi,Pile.boost]
    exact lt_min (bot _ hs i (Instance.mem_Q.mp (Pile.mem_press_Q.mp hi).2).1)
      ((bot _ hs y e.chosen).trans_le (le_max_right ..))
  have hc := a'.cuts hs b (fun _ hi => (Pile.mem_press_Q.mp hi).2) rfl hh
  have hbal := a'.regular.total
  rw [e.active] at hbal
  exact charge_jobs hc hn (Nat.cast_nonneg _) ho hbal

theorem T2_any_ties (ha : Feasible I.r I.p A)
    (path : ∀ t, 0 ≤ t → StackPath I β (atTime A.y t)) (hb : 2 ≤ β) (b : Feasible I.r I.p B) :
    (∀ t, A.queue I.r t ≤ 8*(β+1:ℝ)*(1+I.Lambda)*B.queue I.r t) ∧
    A.flow I.r ≤ 8*(β+1:ℝ)*(1+I.Lambda)*B.flow I.r := by
  suffices h : ∀ t, A.queue I.r t ≤ 8*(β+1:ℝ)*(1+I.Lambda)*B.queue I.r t from
    ⟨h,flow_compare ha b _ (Filter.Eventually.of_forall h)⟩
  intro t
  rcases lt_or_ge t 0 with ht|ht
  · have he : A.jobs I.r t = ∅ := eq_empty_of_forall_notMem fun i hi =>
      ht.not_ge ((I.rn i).trans (Run.mem_jobs.mp hi).1)
    have hn : 0 ≤ I.Lambda := le_min I.rhoI_nn (by positivity)
    rw [Run.queue,he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (B.queue_nonneg ..)
  rw [Run.queue,Instance.jobs_eq ha]
  exact (path _ ht).bound b hb

end OFT

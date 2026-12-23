module

public import OFT.Capacity
public import OFT.Flow

/-! The general-operation bound. No work-conserving hypothesis is
needed on the comparison. Both instantaneous and total costs are
proved against every feasible comparison, including a time-sharing one. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι}
  {A B : Run ι} {β : ℕ} {Λ : ℝ} {R : Rule ι}

theorem Reach.work (hr : Reach I R s) (b : Feasible I.r I.p B) :
    ∑ i, B.y i s.t ≤ ∑ i, s.x i := by
  induction hr with
  | init => simp [State.initial,b.init]
  | @more s a u _ e _ ih =>
    cases a with
    | none => simpa [State.next] using sum_le_sum (s:=univ) fun i _ => e.idle_dom b i
    | some y =>
      have hh := b.capacity s.t u e.lt.le
      rw [sum_sub_distrib] at hh
      simp only [State.next,sum_add_distrib,inc_sum]
      linarith

theorem Reach.busy (hr : Reach I R s) (b : Feasible I.r I.p B)
    (ha : (I.live s).Nonempty) : (B.jobs I.r s.t).Nonempty := by
  by_contra h
  have he (i : ι) : i ∉ B.jobs I.r s.t := fun hi => h ⟨i,hi⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨hi,hp⟩ := Instance.mem_live.mp hi
  have hf : B.C i ≤ s.t := le_of_not_gt fun h' => he i (Run.mem_jobs.mpr ⟨hi,h'⟩)
  have hh : ∑ j, s.x j < ∑ j, B.y j s.t :=
    sum_lt_sum (fun j _ => hr.ok.completed b (he j))
      ⟨i,mem_univ _,hp.trans_eq ((b.hits _ _).mpr hf).symm⟩
  exact hh.not_ge (hr.work b)

theorem Reach.bound (hr : Reach I R s) (b : Feasible I.r I.p B) (hn : 0 ≤ Λ)
    (hw : ∀ i, Allowance (I.g i) Λ) (pol : Dispatch R β) (hb : 2 ≤ β) :
    ((I.live s).card:ℝ) ≤ 8*(β+1:ℝ)*(1+Λ)*B.queue I.r s.t := by
  rcases (I.live s).eq_empty_or_nonempty with he | ha
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (B.queue_nonneg ..)
  obtain ⟨lo,bot⟩ := I.has_bottom
  obtain ⟨h,l,a⟩ := hr.account b hn hw pol hb bot
  obtain ⟨y,hm⟩ : ∃ y, (I.stack s).Move β y := by
    cases he : R (I.board s) with
    | none => exact False.elim (ha.ne_empty (pol.1 _ he))
    | some y => exact ⟨y,pol.2 _ _ he⟩
  have e := hr.ok.snapshot hm
  have a' := e.account b hn hw a hm hb bot
  have hh (i : ι) (hi : i ∈ ((I.stack s).press y).Q) :
      lo < I.mark s lo h y i := by
    rw [Instance.mark_wait hi,Pile.boost]
    exact lt_min (bot _ hr.ok i (Instance.mem_Q.mp (Pile.mem_press_Q.mp hi).2).1)
      ((bot _ hr.ok y e.chosen).trans_le (le_max_right ..))
  have hc := a'.cuts hr.ok b (fun _ hi => (Pile.mem_press_Q.mp hi).2) rfl hh
  have hbal := a'.regular.total
  rw [e.active] at hbal
  exact charge_jobs hc hn (Nat.cast_nonneg _) (hr.busy b ha) hbal

theorem Executes.pointwise (ha : Executes I R A) (b : Feasible I.r I.p B) (hn : 0 ≤ Λ)
    (hw : ∀ i, Allowance (I.g i) Λ) (pol : Dispatch R β) (hb : 2 ≤ β) (t : ℝ) :
    A.queue I.r t ≤ 8*(β+1:ℝ)*(1+Λ)*B.queue I.r t := by
  rcases lt_or_ge t 0 with h|h
  · have he : A.jobs I.r t = ∅ := by
      exact eq_empty_of_forall_notMem fun i hi =>
        h.not_ge ((I.rn i).trans (Run.mem_jobs.mp hi).1)
    rw [Run.queue,he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (B.queue_nonneg ..)
  rw [Run.queue,Instance.jobs_eq ha.feasible]
  exact (ha.reach t h).bound b hn hw pol hb

theorem Executes.upper (ha : Executes I R A) (b : Feasible I.r I.p B) (hn : 0 ≤ Λ)
    (hw : ∀ i, Allowance (I.g i) Λ) (pol : Dispatch R β) (hb : 2 ≤ β) :
    A.flow I.r ≤ 8*(β+1:ℝ)*(1+Λ)*B.flow I.r :=
  flow_compare ha.feasible b _ (Filter.Eventually.of_forall (ha.pointwise b hn hw pol hb))

def stackRun (I : Instance ι) (β : ℕ) := schedule I (dispatch β).sound

theorem stack_exec (I : Instance ι) (β : ℕ) : Executes I (stackRule β) (stackRun I β) :=
  runs I (dispatch β).sound

theorem stack_causal (I J : Instance ι) (β : ℕ) (t : ℝ)
    (h : SameSignals I J (stackRun I β) (stackRun J β) t) :
    ∀ i, (stackRun I β).y i t = (stackRun J β).y i t :=
  causal (stack_exec I β) (stack_exec J β) (stack_stable I β) (stack_stable J β) h

/-- T2 with any pair of valid caps, hence their attained instance maxima.
The rule is independent of both caps. -/
theorem operation_bound {ρ : ℝ} {m₂ : ℕ} (hρ : 0 ≤ ρ)
    (hp : ∀ i, PrefixBound (I.g i) ρ) (hc : ∀ i, ChunkBound (I.g i) m₂)
    (hb : 2 ≤ β) (b : Feasible I.r I.p B) :
    let Λ := min ρ (2*m₂:ℝ)
    (∀ t, (stackRun I β).queue I.r t ≤ 8*(β+1:ℝ)*(1+Λ)*B.queue I.r t) ∧
      (stackRun I β).flow I.r ≤ 8*(β+1:ℝ)*(1+Λ)*B.flow I.r := by
  have hw (i : ι) := ((hp i).allow hρ).inter ((hc i).allow (I.pos i))
  have hn : 0 ≤ min ρ (2*m₂:ℝ) := le_min hρ (by positivity)
  exact ⟨(stack_exec I β).pointwise b hn hw (dispatch β) hb,
    (stack_exec I β).upper b hn hw (dispatch β) hb⟩

end OFT

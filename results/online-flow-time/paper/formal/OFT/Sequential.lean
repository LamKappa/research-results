module

public import OFT.Parameters

/-! The sequential, no-estimate result is proved directly on realized
positive operation chains, before any reduction from full lists. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
variable {ι : Type} [Fintype ι] {I : Instance ι} {A B : Run ι}
  {β m : ℕ} {R : Rule ι} {slot : Bool}

/-- T2 for every fixed dispatcher satisfying the stated rule. -/
theorem T2_dispatch (pol : Dispatch R β) (hb : 2 ≤ β)
    (ha : Executes I R A) (b : Feasible I.r I.p B) :
    (∀ t, A.queue I.r t ≤ 8*(β+1:ℝ)*(1+I.Lambda)*B.queue I.r t) ∧
    A.flow I.r ≤ 8*(β+1:ℝ)*(1+I.Lambda)*B.flow I.r := by
  have hw (i : ι) : Allowance (I.g i) I.Lambda :=
    ((I.prefixes i).allow I.rhoI_nn).inter ((I.chunks i).allow (I.pos i))
  have hn : 0 ≤ I.Lambda := le_min I.rhoI_nn (by positivity)
  exact ⟨ha.pointwise b hn hw pol hb,ha.upper b hn hw pol hb⟩

/-- A single deterministic rule, with causal service, covers both
time models. The threshold alone is supplied to the rule. -/
theorem T2 (I : Instance ι) (hb : 2 ≤ β) (hg : slot = true → I.Grid) :
    Legal slot I.r I.p (stackRun I β) ∧
    (∀ (J : Instance ι) (t : ℝ), SameSignals I J (stackRun I β) (stackRun J β) t →
      ∀ i, (stackRun I β).y i t = (stackRun J β).y i t) ∧
    ∀ B, Feasible I.r I.p B →
      (∀ t, (stackRun I β).queue I.r t ≤ 8*(β+1:ℝ)*(1+I.Lambda)*B.queue I.r t) ∧
      (stackRun I β).flow I.r ≤ 8*(β+1:ℝ)*(1+I.Lambda)*B.flow I.r :=
  ⟨(stack_exec I β).legal hg,fun J t => stack_causal I J β t,
    fun _ b => T2_dispatch (dispatch β) hb (stack_exec I β) b⟩

theorem prefix_upper {L : ℝ} (hn : 0 ≤ L)
    (hp : ∀ i, PrefixBound (I.g i) L) (b : Feasible I.r I.p B) :
    (stackRun I 2).flow I.r ≤ 24*(1+L)*B.flow I.r := by
  have h := (stack_exec I 2).upper b hn (fun i => (hp i).allow hn) (dispatch 2) le_rfl
  convert h using 1
  push_cast;ring

theorem sequential_upper (I : Instance ι) (hm : ∀ i, (I.g i).length ≤ m)
    (hg : slot = true → I.Grid) :
    Legal slot I.r I.p (stackRun I 2) ∧
    (∀ J t, SameSignals I J (stackRun I 2) (stackRun J 2) t →
      ∀ i, (stackRun I 2).y i t = (stackRun J 2).y i t) ∧
    ∀ B, Feasible I.r I.p B →
      (stackRun I 2).flow I.r ≤ 24*(1+(m:ℝ))*B.flow I.r :=
  ⟨(stack_exec I 2).legal hg,fun J t => stack_causal I J 2 t,
    fun _ b => prefix_upper (Nat.cast_nonneg _) (fun i => PrefixBound.of_length (hm i)) b⟩

/-- Unit slots. Neither the number of operations nor a total-size
estimate is present on the board or in stackRule 2. -/
theorem no_estimate_slots (I : Instance ι) (hg : I.Grid) :
    Legal true I.r I.p (stackRun I 2) ∧
    (∀ J t, SameSignals I J (stackRun I 2) (stackRun J 2) t →
      ∀ i, (stackRun I 2).y i t = (stackRun J 2).y i t) ∧
    ∀ m : ℕ, (∀ i, (I.g i).length ≤ m) → ∀ B, Legal true I.r I.p B →
      (stackRun I 2).flow I.r ≤ 24*(1+(m:ℝ))*B.flow I.r :=
  ⟨(stack_exec I 2).legal fun _ => hg,fun J t => stack_causal I J 2 t,
    fun _ hm B b => (sequential_upper (slot:=true) I hm (fun _ => hg)).2.2 B b.1⟩

theorem quarter (I : Instance ι) (b : Feasible I.r I.p B) :
    (stackRun I 3).flow I.r ≤ 96*(I.m₂:ℝ)*B.flow I.r ∧
    ∀ m : ℕ, (∀ i, (I.g i).length ≤ m) →
      (stackRun I 3).flow I.r ≤ 32*(1+(m:ℝ))*B.flow I.r := by
  constructor
  · cases isEmpty_or_nonempty ι with
    | inl he => simp [Run.flow]
    | inr he =>
      obtain ⟨i⟩ := he
      have h : 1 ≤ (I.m₂:ℝ) := by exact_mod_cast I.m₂_pos i
      have h' := (T2_dispatch (dispatch 3) (by decide) (stack_exec I 3) b).2
      refine h'.trans (mul_le_mul_of_nonneg_right ?_ b.cost_nn)
      push_cast;unfold Instance.Lambda
      linarith [min_le_right I.rhoI (2*(I.m₂:ℝ))]
  · intro m hm
    have h := (stack_exec I 3).upper b (Nat.cast_nonneg m)
      (fun i => (PrefixBound.of_length (hm i)).allow (Nat.cast_nonneg _)) (dispatch 3) (by decide)
    convert h using 1
    push_cast;ring

end OFT

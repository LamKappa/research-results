module

public import OFT.UnknownCount

/-! Independent of the job count and of the placement and number of
zero operations. The premise consists only of live IDs, releases and
the records of positive disclosures. It never compares service. -/
@[expose] public section

noncomputable section
namespace OFT.Padded
open Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {I : Padded ι} {J : Padded κ}
  {f : ι ↪ ℕ} {g : κ ↪ ℕ} {A : Run ι} {B : Run κ} {t : ℝ}

def PositiveHistory (I : Padded ι) (J : Padded κ) (f : ι ↪ ℕ) (g : κ ↪ ℕ)
    (A : Run ι) (B : Run κ) (t : ℝ) : Prop :=
  ∀ v, v < t →
    (A.jobs I.r v).map f = (B.jobs J.r v).map g ∧
    ∀ i ∈ A.jobs I.r v, ∀ j ∈ B.jobs J.r v, f i = g j →
      I.r i = J.r j ∧ ∃ a b : Cursor, a.Fits (I.g i) (A.y i v) ∧ b.Fits (J.g j) (B.y j v) ∧
        skipZero a.pre = skipZero b.pre ∧ a.d = b.d

theorem PositiveHistory.boards (h : PositiveHistory I J f g A B t)
    (a : Feasible I.chain.r I.chain.p A) (b : Feasible J.chain.r J.chain.p B) :
    MatchBoards I.chain J.chain f g A B t := by
  apply match_live a b
  intro v _ hv _
  obtain ⟨he,hm⟩ := h v hv
  refine ⟨he,?_⟩
  intro i hi j hj hij
  obtain ⟨hr,u,w,hu,hw,hp,hd⟩ := hm i hi j hj hij
  exact ⟨hr,(Cursor.skip (I.int i) hu).trans (by
    rw [hp,hd]
    exact (Cursor.skip (J.int j) hw).symm)⟩

def operate (I : Padded ι) (f : ι ↪ ℕ) (R : Rule ℕ) (hs : R.Sound) :=
  schedule I.chain (pull_sound hs f)

theorem operate_causal {R : Rule ℕ} (hs : R.Sound)
    (sa : Stable I.chain (pull R f)) (sb : Stable J.chain (pull R g))
    (h : PositiveHistory I J f g (I.operate f R hs) (J.operate g R hs) t) :
    MatchY f g (I.operate f R hs) (J.operate g R hs) t := by
  have a := runs I.chain (pull_sound hs f)
  have b := runs J.chain (pull_sound hs g)
  exact uniform hs a b sa sb (h.boards a.feasible b.feasible)

theorem operate_cost (I : Padded ι) (f : ι ↪ ℕ) {R : Rule ℕ} {β : ℕ}
    (h : Dispatch R β) (hb : 2 ≤ β) :
    let A := I.operate f R h.sound
    Legal true I.r I.p A ∧
    ∀ B, Feasible I.r I.p B →
      (∀ t, A.queue I.r t ≤ 8*(β+1:ℝ)*(1+I.chain.Lambda)*B.queue I.r t) ∧
      (∀ m : ℕ, (∀ i, (I.g i).length ≤ m) →
        A.flow I.r ≤ 8*(β+1:ℝ)*(1+m:ℝ)*B.flow I.r) ∧
      A.flow I.r ≤ 24*(β+1:ℝ)*I.chain.m₂*B.flow I.r := by
  have ex := runs I.chain (pull_sound h.sound f)
  have pol := named_dispatch h f
  refine ⟨?_,?_⟩
  · rw [←I.same_size];exact ex.legal (fun _ => I.grid)
  intro B b
  rw [←I.same_size] at b
  have h' := T2_dispatch pol hb ex b
  refine ⟨h'.1,?_,?_⟩
  · intro m hm
    exact ex.upper b (Nat.cast_nonneg m) (fun i =>
      (PrefixBound.of_length ((skip_len _).trans (hm i))).allow (Nat.cast_nonneg _)) pol hb
  · cases isEmpty_or_nonempty ι with
    | inl he => simp [Run.flow]
    | inr he =>
      obtain ⟨i⟩ := he
      have h1 : 1 ≤ (I.chain.m₂:ℝ) := by exact_mod_cast I.chain.m₂_pos i
      refine h'.2.trans (mul_le_mul_of_nonneg_right ?_ b.cost_nn)
      have h2 : 1+I.chain.Lambda ≤ 3*I.chain.m₂ := by
        unfold Instance.Lambda
        linarith [min_le_right I.chain.rhoI (2*(I.chain.m₂:ℝ))]
      linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8*(β+1:ℝ) by positivity)]

/-- Single no-estimate scheduler for the raw ESA model. The number
of jobs, amount of padding and positive operation cap are unrestricted. -/
theorem ESA_uniform (I : Padded ι) (f : ι ↪ ℕ) :
    let R := stackRule (ι:=ℕ) 2
    let A := I.operate f R (dispatch 2).sound
    Legal true I.r I.p A ∧
    (∀ {κ : Type} [Fintype κ] (J : Padded κ) (g : κ ↪ ℕ) (t : ℝ),
      PositiveHistory I J f g A (J.operate g R (dispatch 2).sound) t →
      MatchY f g A (J.operate g R (dispatch 2).sound) t) ∧
    ∀ m : ℕ, (∀ i, (I.g i).length ≤ m) → ∀ B, Legal true I.r I.p B →
      A.flow I.r ≤ 24*(1+(m:ℝ))*B.flow I.r := by
  have h := operate_cost I f (dispatch 2) le_rfl
  refine ⟨h.1,fun J g _ => operate_causal _ (named_stack_stable _ _ _) (named_stack_stable _ _ _),?_⟩
  intro m hm B b
  convert (h.2 B b.1).2.1 m hm using 1
  push_cast;ring

theorem ESA_quarter_uniform (I : Padded ι) (f : ι ↪ ℕ) :
    let R := esaRule (ι:=ℕ)
    let A := I.operate f R esa_dispatch.sound
    Legal true I.r I.p A ∧
    (∀ {κ : Type} [Fintype κ] (J : Padded κ) (g : κ ↪ ℕ) (t : ℝ),
      PositiveHistory I J f g A (J.operate g R esa_dispatch.sound) t →
      MatchY f g A (J.operate g R esa_dispatch.sound) t) ∧
    ∀ B, Feasible I.r I.p B →
      A.flow I.r ≤ 96*(I.chain.m₂:ℝ)*B.flow I.r ∧
      ∀ m : ℕ, (∀ i, (I.g i).length ≤ m) → A.flow I.r ≤ 32*(1+(m:ℝ))*B.flow I.r := by
  have h := operate_cost I f esa_dispatch (by decide)
  refine ⟨h.1,fun J g _ => operate_causal _ (named_esa_stable _ _) (named_esa_stable _ _),?_⟩
  intro B b
  constructor
  · convert (h.2 B b).2.2 using 1
    push_cast;ring
  · intro m hm
    convert (h.2 B b).2.1 m hm using 1
    push_cast;ring

end OFT.Padded

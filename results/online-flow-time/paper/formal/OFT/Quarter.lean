module

public import OFT.Ties

/-! At the quarter threshold we can use the ESA active-operation
tie-break. Additional ties are resolved by a fixed selector. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type}
namespace Pile

def Best (s : Pile ι) (β : ℕ) (p : ι → ℝ) (y : ι) :=
  s.Move β y ∧ ∀ i, s.Move β i → p y ≤ p i

theorem best_exists (s : Pile ι) (β : ℕ) (p : ι → ℝ) (hn : s.active.Nonempty) :
    ∃ y, s.Best β p y := by
  obtain ⟨i,hi⟩ := s.exists_move β hn
  let U := s.active.filter (s.Move β)
  have hm (j : ι) (hj : s.Move β j) : j ∈ U := mem_filter.mpr ⟨hj.mem,hj⟩
  obtain ⟨y,hy,hmin⟩ := U.exists_min_image p ⟨i,hm i hi⟩
  exact ⟨y,(mem_filter.mp hy).2,fun j hj => hmin _ (hm _ hj)⟩

def small (s : Pile ι) (β : ℕ) (p : ι → ℝ) : Option ι :=
  if h : s.active.Nonempty then some (s.best_exists β p h).choose else none

theorem small_spec (s : Pile ι) (β : ℕ) (p : ι → ℝ) :
    (s.small β p = none → s.active = ∅) ∧ ∀ i, s.small β p = some i → s.Best β p i := by
  unfold small
  split
  · rename_i h
    refine ⟨by simp,?_⟩
    intro i he;obtain rfl := Option.some.inj he
    exact (s.best_exists β p h).choose_spec
  · rename_i h
    simp [not_nonempty_iff_eq_empty.mp h]

theorem small_stays {s : Pile ι} {β : ℕ} {p : ι → ℝ} {y : ι}
    (he : Disjoint s.P s.Q) (h : s.small β p = some y) :
    (s.press y).small β p = some y := by
  have hv := ((s.small_spec β p).2 _ h).1
  rcases hv with ⟨hy,hb,hq,ht⟩|⟨hy,_⟩
  · cases hh : (s.press y).small β p with
    | none =>
      have hem := ((s.press y).small_spec β p).1 hh
      have hl : y ∈ (s.press y).active := mem_active.mpr (Or.inl (mem_insert_self ..))
      simp [hem] at hl
    | some j =>
      have h' := (((s.press y).small_spec β p).2 _ hh).1
      rcases h' with h'|h'
      · exact False.elim ((hq _ (mem_press_Q.mp h'.1).2).not_gt
          (h'.2.2.2 _ (mem_insert_self ..)))
      · rcases mem_press_P.mp h'.1.1 with e|hm
        · rw [e]
        · exact False.elim ((ht j hm).not_ge (h'.1.2 _ (mem_insert_self ..)))
  · have hn := disjoint_left.mp he hy.1
    simpa [press,hy.1,hn,erase_eq_of_notMem] using h

theorem Best.shortest {s : Pile ι} {β : ℕ} {p : ι → ℝ} {y : ι}
    (hd : Disjoint s.P s.Q) (h : s.Best β p y) (hy : y ∈ s.Q)
    (j : ι) (hj : j ∈ s.Q) (he : s.c j = s.c y) : p y ≤ p j := by
  rcases h.1 with h'|h'
  · exact h.2 _ (Or.inl ⟨hj,h'.2.1,by rw [he];exact h'.2.2.1,by rw [he];exact h'.2.2.2⟩)
  · exact False.elim (disjoint_left.mp hd h'.1.1 hy)

end Pile

def esaRule : Rule ι := fun b => b.pile.small 3 (fun i => (b.op i).d)

theorem esa_dispatch : Dispatch (esaRule (ι:=ι)) 3 :=
  ⟨fun b he => b.active.symm.trans ((b.pile.small_spec _ _).1 he),
    fun b i he => ((b.pile.small_spec _ _).2 i he).1⟩

theorem esa_shortest {b : Board ι} {y : ι} (e : esaRule b = some y) (hy : y ∈ b.pile.Q)
    (j : ι) (hj : j ∈ b.pile.Q) (he : b.pile.c j = b.pile.c y) :
    (b.op y).d ≤ (b.op j).d :=
  ((b.pile.small_spec 3 (fun i => (b.op i).d)).2 _ e).shortest b.apart hy j hj he

theorem esa_trigger (b : Board ι) : b.pile.P.card ≤ 3*b.pile.Q.card ↔
    (b.live.card:ℝ)/4 ≤ (b.pile.Q.card:ℝ) := by
  have hh : b.live.card = b.pile.P.card + b.pile.Q.card := by
    rw [←b.active]; exact card_union_of_disjoint b.apart
  rw [hh,div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  push_cast
  have h' : (b.pile.P.card:ℝ) ≤ 3*b.pile.Q.card ↔ b.pile.P.card ≤ 3*b.pile.Q.card := by
    norm_cast
  rw [←h'];constructor <;> intro h <;> linarith

variable [Fintype ι]

theorem esa_stable (I : Instance ι) : Stable I esaRule := by
  intro s a u v e hr hv hu
  cases a with
  | none => exact esa_dispatch.sound.rest ((e.between hv hu).1.trans (e.idle rfl))
  | some i =>
    unfold esaRule
    change (I.stack (s.next (some i) v)).small _ _ = _
    rw [e.inside rfl hv hu,(e.between hv hu).2.1]
    exact Pile.small_stays (Board.apart _) hr

def esaRun (I : Instance ι) := schedule I esa_dispatch.sound

theorem esa_quarter (I : Instance ι) (hg : I.Grid) :
    Legal true I.r I.p (esaRun I) ∧
    (∀ J t, SameSignals I J (esaRun I) (esaRun J) t → ∀ i, (esaRun I).y i t = (esaRun J).y i t) ∧
    ∀ B, Feasible I.r I.p B → (esaRun I).flow I.r ≤ 96*(I.m₂:ℝ)*B.flow I.r ∧
      ∀ m : ℕ, (∀ i, (I.g i).length ≤ m) → (esaRun I).flow I.r ≤ 32*(1+(m:ℝ))*B.flow I.r := by
  have ha : Executes I esaRule (esaRun I) := runs _ _
  refine ⟨ha.legal (fun _ => hg),fun J t =>
    causal ha (runs J esa_dispatch.sound) (esa_stable _) (esa_stable _),?_⟩
  intro B b
  constructor
  · cases isEmpty_or_nonempty ι with
    | inl he => simp [Run.flow]
    | inr he =>
      obtain ⟨i⟩ := he
      have h : 1 ≤ (I.m₂:ℝ) := by exact_mod_cast I.m₂_pos i
      have h' := (T2_dispatch esa_dispatch (by decide) ha b).2
      refine h'.trans (mul_le_mul_of_nonneg_right ?_ b.cost_nn)
      push_cast;unfold Instance.Lambda
      linarith [min_le_right I.rhoI (2*(I.m₂:ℝ))]
  · intro m hm
    have h := ha.upper b (Nat.cast_nonneg m)
      (fun i => (PrefixBound.of_length (hm i)).allow (Nat.cast_nonneg _)) esa_dispatch (by decide)
    convert h using 1
    push_cast;ring

end OFT

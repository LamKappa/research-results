module

public import OFT.Causality

/-! Intrinsic stack membership. A job is on the stack precisely when
its current chunk has received positive service. The classes of these
jobs will be distinct, so a set with a class order suffices. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

structure Pile (ι : Type) where
  P : Finset ι
  Q : Finset ι
  c : ι → ℤ

variable {ι : Type}

def Board.pile (b : Board ι) : Pile ι :=
  ⟨b.live.filter (fun i => (b.op i).Started (b.x i)),
   b.live.filter (fun i => ¬ (b.op i).Started (b.x i)),fun i => (b.op i).cls⟩

@[simp] theorem Board.mem_P {b : Board ι} {i : ι} :
    i ∈ b.pile.P ↔ i ∈ b.live ∧ (b.op i).Started (b.x i) := mem_filter

@[simp] theorem Board.mem_Q {b : Board ι} {i : ι} :
    i ∈ b.pile.Q ↔ i ∈ b.live ∧ ¬(b.op i).Started (b.x i) := mem_filter

namespace Pile

def active (s : Pile ι) := s.P ∪ s.Q

def Top (s : Pile ι) (y : ι) := y ∈ s.P ∧ ∀ i ∈ s.P, s.c y ≤ s.c i

/-- Either push a minimum, or keep the top exactly when no push is due. -/
def Move (s : Pile ι) (β : ℕ) (y : ι) :=
  (y ∈ s.Q ∧ s.P.card ≤ β*s.Q.card ∧ (∀ j ∈ s.Q, s.c y ≤ s.c j) ∧
    ∀ j ∈ s.P, s.c y < s.c j) ∨
  (s.Top y ∧ (β*s.Q.card < s.P.card ∨ ∀ j ∈ s.Q, s.c y ≤ s.c j))

def press (s : Pile ι) (y : ι) : Pile ι := ⟨insert y s.P,s.Q.erase y,s.c⟩

def boost (s : Pile ι) (h : ι → ℤ) (y i : ι) := min (s.c i) (max (h i) (s.c y))

variable {s : Pile ι} {β : ℕ} {i j y : ι}

@[simp] theorem mem_active : i ∈ s.active ↔ i ∈ s.P ∨ i ∈ s.Q := mem_union
@[simp] theorem mem_press_P : i ∈ (s.press y).P ↔ i = y ∨ i ∈ s.P := mem_insert
@[simp] theorem mem_press_Q : i ∈ (s.press y).Q ↔ i ≠ y ∧ i ∈ s.Q := mem_erase
@[simp] theorem press_c (s : Pile ι) (y : ι) : (s.press y).c = s.c := rfl

theorem Move.mem (h : s.Move β y) : y ∈ s.active :=
  mem_active.mpr (h.elim (fun hp => .inr hp.1) (fun ht => .inl ht.1.1))

theorem Move.live (h : s.Move β y) : (s.press y).active = s.active := by
  have hm := mem_active.mp h.mem
  ext i;simp only [mem_active,mem_press_P,mem_press_Q]
  by_cases he : i = y
  · subst i;simp [hm]
  · simp [he]

theorem Move.top (h : s.Move β y) : (s.press y).Top y := by
  refine ⟨mem_insert_self ..,?_⟩
  intro j hj
  rcases mem_press_P.mp hj with rfl|hj
  · exact le_rfl
  · exact h.elim (fun hp => (hp.2.2.2 _ hj).le) (fun ht => ht.1.2 _ hj)

theorem exists_move (s : Pile ι) (β : ℕ) (hn : s.active.Nonempty) :
    ∃ i, s.Move β i := by
  rcases s.P.eq_empty_or_nonempty with he|hp
  · have hq : s.Q.Nonempty := by simpa [active,he] using hn
    obtain ⟨i,hi,hmin⟩ := s.Q.exists_min_image s.c hq
    exact ⟨i,Or.inl ⟨hi,by simp [he],hmin,by simp [he]⟩⟩
  obtain ⟨i,hi,hmin⟩ := s.P.exists_min_image s.c hp
  by_cases h : s.P.card ≤ β*s.Q.card
  · by_cases e : ∀ j ∈ s.Q, s.c i ≤ s.c j
    · exact ⟨i,Or.inr ⟨⟨hi,hmin⟩,Or.inr e⟩⟩
    push Not at e
    obtain ⟨j,hj,hj'⟩ := e
    obtain ⟨k,hk,hk'⟩ := s.Q.exists_min_image s.c ⟨j,hj⟩
    exact ⟨k,Or.inl ⟨hk,h,hk',fun l hl => (hk' _ hj).trans_lt (hj'.trans_le (hmin _ hl))⟩⟩
  · exact ⟨i,Or.inr ⟨⟨hi,hmin⟩,Or.inl (lt_of_not_ge h)⟩⟩

def pick (s : Pile ι) (β : ℕ) : Option ι :=
  if h : s.active.Nonempty then some (s.exists_move β h).choose else none

theorem pick_spec (s : Pile ι) (β : ℕ) :
    (s.pick β = none → s.active = ∅) ∧ ∀ i, s.pick β = some i → s.Move β i := by
  unfold pick
  split
  · rename_i h
    refine ⟨by simp,?_⟩
    intro i he;obtain rfl := Option.some.inj he
    exact (s.exists_move β h).choose_spec
  · rename_i h
    simp [not_nonempty_iff_eq_empty.mp h]

theorem Move.continue (h : s.Move β y) (he : Disjoint s.P s.Q)
    (hp : (s.press y).pick β = some j) (hs : s.pick β = some y) : y = j := by
  rcases h with ⟨hy,_,hq,ht⟩|⟨hy,_⟩
  · have hq' : ∀ k ∈ (s.press y).Q, s.c y ≤ s.c k := fun k hk => hq _ (mem_press_Q.mp hk).2
    rcases ((s.press y).pick_spec β).2 j hp with h'|h'
    · exact False.elim ((hq' _ h'.1).not_gt (h'.2.2.2 _ (mem_insert_self ..)))
    · rcases mem_press_P.mp h'.1.1 with e|hm
      · exact e.symm
      · exact False.elim ((ht j hm).not_ge (h'.1.2 _ (mem_insert_self ..)))
  · have hh : s.press y = s := by
      have hn := disjoint_left.mp he hy.1
      simp [press,hy.1,hn,erase_eq_of_notMem]
    rw [hh,hs] at hp;exact Option.some.inj hp

end Pile

theorem Board.active (b : Board ι) : b.pile.active = b.live := by
  ext i;simp;tauto

theorem Board.apart (b : Board ι) : Disjoint b.pile.P b.pile.Q :=
  disjoint_left.mpr fun _ hp hq => (mem_Q.mp hq).2 (mem_P.mp hp).2

def Dispatch (R : Rule ι) (β : ℕ) :=
  (∀ b, R b = none → b.live = ∅) ∧ ∀ b i, R b = some i → b.pile.Move β i

theorem Dispatch.sound {R : Rule ι} {β : ℕ} (h : Dispatch R β) : R.Sound :=
  fun b => ⟨h.1 b,fun i e => by simpa only [Board.active] using (h.2 b i e).mem⟩

def stackRule (β : ℕ) : Rule ι := fun b => b.pile.pick β

theorem dispatch (β : ℕ) : Dispatch (stackRule (ι:=ι) β) β := by
  exact ⟨fun b h => b.active.symm.trans ((b.pile.pick_spec β).1 h),
    fun b => (b.pile.pick_spec β).2⟩

end OFT

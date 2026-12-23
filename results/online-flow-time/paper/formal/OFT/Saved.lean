module

public import OFT.Interior

/-! Each stack entry keeps a waiting subset from its push. All those
jobs still wait, and their effective classes dominate its own. -/
@[expose] public section

noncomputable section
namespace OFT.Pile
open Finset
open scoped Classical
variable {ι : Type} {s w : Pile ι} {β : ℕ} {h h' : ι → ℤ} {y : ι}

def below (s : Pile ι) (z : ι) := s.P.filter fun i => s.c z ≤ s.c i

structure Regular (s : Pile ι) (β : ℕ) (h : ι → ℤ) : Prop where
  apart : Disjoint s.P s.Q
  chain : ∀ i ∈ s.P, ∀ j ∈ s.P, s.c i = s.c j → i = j
  height : ∀ i ∈ s.Q, h i ≤ s.c i
  saved : ∀ z ∈ s.P, ∃ W : Finset ι, W ⊆ s.Q ∧ (∀ j ∈ W, s.c z ≤ h j) ∧
    (s.below z).card ≤ β * W.card + β + 1

theorem Regular.balance (r : s.Regular β h) : s.P.card ≤ β*s.Q.card + β+1 := by
  rcases s.P.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨z,hz,hmin⟩ := s.P.exists_min_image s.c e
  obtain ⟨W,hw,_,he⟩ := r.saved z hz
  rw [below,filter_true_of_mem (fun i hi => hmin i hi)] at he
  exact he.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left β (card_le_card hw)) β) 1)

theorem Regular.total (r : s.Regular β h) :
    (s.active.card:ℝ) ≤ (β+1:ℝ)*(s.Q.card+1:ℝ) := by
  rw [active,card_union_of_disjoint r.apart]
  have hb : (s.P.card:ℝ) ≤ (β:ℝ)*s.Q.card+β+1 := by exact_mod_cast r.balance
  push_cast; linarith

/-- Remove some stack entries, keep all old waiting jobs and add any
number of new waiters (releases or the promoted job). -/
theorem Regular.keep (r : s.Regular β h) (ha : Disjoint w.P w.Q)
    (hp : w.P ⊆ s.P) (hq : s.Q ⊆ w.Q)
    (hc : ∀ i ∈ w.P, w.c i = s.c i) (hh : ∀ i ∈ s.Q, h i ≤ h' i)
    (hu : ∀ i ∈ w.Q, h' i ≤ w.c i) : w.Regular β h' := by
  refine ⟨ha,?_,hu,?_⟩
  · intro i hi j hj e
    exact r.chain i (hp hi) j (hp hj) ((hc _ hi).symm.trans (e.trans (hc _ hj)))
  · intro z hz
    obtain ⟨W,hw,hc',he⟩ := r.saved z (hp hz)
    refine ⟨W,hw.trans hq,fun i hi => (hc z hz).le.trans ((hc' _ hi).trans (hh _ (hw hi))),?_⟩
    refine (card_le_card ?_).trans he
    intro j hj
    obtain ⟨hj,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hp hj,by rwa [←hc _ hj,←hc _ hz]⟩

theorem Regular.pressed (r : s.Regular β h) (m : s.Move β y) :
    (s.press y).Regular β (s.boost h y) := by
  have hy (z : ι) (hz : z ∈ s.P) (hne : z ≠ y) : s.c y < s.c z := by
    rcases m with h'|h'
    · exact h'.2.2.2 _ hz
    · exact lt_of_le_of_ne (h'.1.2 _ hz)
        (fun e => hne (r.chain z hz y h'.1.1 e.symm))
  refine ⟨?_,?_,?_,?_⟩
  · refine disjoint_left.mpr ?_
    intro j hj he
    obtain ⟨hne,hq⟩ := mem_press_Q.mp he
    exact disjoint_left.mp r.apart (Or.resolve_left (mem_press_P.mp hj) hne) hq
  · intro i hi j hj hc
    simp only [press_c] at hc
    rcases mem_press_P.mp hi with rfl|hip
    · rcases mem_press_P.mp hj with rfl|hjp
      · rfl
      · exact by_contra fun e => (hy j hjp (Ne.symm e)).ne hc
    · rcases mem_press_P.mp hj with rfl|hj
      · exact by_contra fun e => (hy i hip e).ne hc.symm
      · exact r.chain i hip j hj hc
  · exact fun i _ => min_le_left ..
  · intro z hz
    by_cases hold : z ∈ s.P
    · obtain ⟨W,hw,hh,he⟩ := r.saved z hold
      have hw' : W ⊆ (s.press y).Q := by
        intro j hj
        have hj' := hw hj
        refine mem_press_Q.mpr ⟨?_,hj'⟩
        rintro rfl
        have hn : z ≠ j := by rintro rfl;exact disjoint_left.mp r.apart hold hj'
        exact (hy _ hold hn).not_ge ((hh _ hj).trans (r.height _ hj'))
      refine ⟨W,hw',fun i hi => le_min ((hh i hi).trans (r.height _ (hw hi)))
        ((hh i hi).trans (le_max_left ..)),?_⟩
      refine (card_le_card ?_).trans he
      intro i hi
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨?_,hc⟩
      rcases mem_press_P.mp hi with rfl|hi
      · by_cases he : z = i
        · rwa [←he]
        · exact False.elim ((hy z hold he).not_ge hc)
      · exact hi
    · have he := (mem_press_P.mp hz).resolve_right hold
      subst z
      rcases m with ⟨hy',hb,hq,_⟩|hh
      · refine ⟨(s.press y).Q,Subset.rfl,fun j hj =>
          le_min (hq _ (mem_press_Q.mp hj).2) (le_max_right ..),?_⟩
        have eq : s.Q.card = (s.press y).Q.card+1 := (card_erase_add_one hy').symm
        have hp : (s.press y).P.card ≤ s.P.card+1 := card_insert_le ..
        rw [eq,Nat.mul_add,Nat.mul_one] at hb
        exact (card_le_card (filter_subset ..)).trans (hp.trans (Nat.add_le_add_right hb 1))
      · exact False.elim (hold hh.1.1)

end OFT.Pile

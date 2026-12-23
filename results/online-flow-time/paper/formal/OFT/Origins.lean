module

public import OFT.Shift
public import OFT.Account

/-! The literal old waiting set in Lemma 1. The diagnostic array is
updated only on a fresh push. Its entries have no role in dispatch. -/
@[expose] public section

noncomputable section
namespace OFT.Pile
open Finset
open scoped Classical
variable {ι : Type} {P W : Pile ι} {o : ι → Finset ι} {h h' : ι → ℤ}
  {β : ℕ} {i y : ι}

def stamp (P : Pile ι) (o : ι → Finset ι) (y z : ι) : Finset ι :=
  if z = y ∧ y ∈ P.Q then (P.press y).Q else o z

def Stored (P : Pile ι) (h : ι → ℤ) (β : ℕ) (o : ι → Finset ι) :=
  ∀ z ∈ P.P, o z ⊆ P.Q ∧ (∀ j ∈ o z, P.c z ≤ h j) ∧
    (P.below z).card ≤ β*(o z).card+β+1

theorem Stored.keep (r : P.Stored h β o) (hp : W.P ⊆ P.P) (hq : P.Q ⊆ W.Q)
    (hc : ∀ i ∈ W.P, W.c i = P.c i) (hh : ∀ i ∈ P.Q, h i ≤ h' i) :
    W.Stored h' β o := by
  intro z hz
  obtain ⟨hw,hw',he⟩ := r z (hp hz)
  refine ⟨hw.trans hq,fun i hi => (hc z hz).le.trans ((hw' _ hi).trans (hh _ (hw hi))),?_⟩
  refine (card_le_card ?_).trans he
  intro j hj
  obtain ⟨hj,e⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hp hj,by rwa [←hc _ hj,←hc _ hz]⟩

theorem Stored.push (r : P.Stored h β o) (hr : P.Regular β h) (m : P.Move β y) :
    (P.press y).Stored (P.boost h y) β (P.stamp o y) := by
  intro z hz
  by_cases hold : z ∈ P.P
  · have hne : ¬(z = y ∧ y ∈ P.Q) := by
      rintro ⟨rfl,hq⟩;exact disjoint_left.mp hr.apart hold hq
    rw [stamp,ite_eq_right hne]
    obtain ⟨hw,hh,he⟩ := r z hold
    have hsub : o z ⊆ (P.press y).Q := by
      intro j hj
      refine mem_press_Q.mpr ⟨?_,hw hj⟩
      rintro rfl
      rcases m with h'|h'
      · exact (h'.2.2.2 z hold).not_ge ((hh _ hj).trans (hr.height _ (hw hj)))
      · exact disjoint_left.mp hr.apart h'.1.1 (hw hj)
    refine ⟨hsub,fun j hj => le_min ((hh _ hj).trans (hr.height _ (hw hj)))
      ((hh _ hj).trans (le_max_left ..)),(card_le_card ?_).trans he⟩
    intro j hj
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨?_,hc⟩
    rcases mem_press_P.mp hj with rfl|h'
    · rcases m with h'|h'
      · exact False.elim ((h'.2.2.2 z hold).not_ge hc)
      · exact h'.1.1
    · exact h'
  · have he := (mem_press_P.mp hz).resolve_right hold
    subst z
    rcases m with ⟨hq,hb,hm,_⟩|h'
    · rw [stamp,ite_eq_left (And.intro rfl hq)]
      refine ⟨Subset.rfl,fun j hj =>
        le_min (hm _ (mem_press_Q.mp hj).2) (le_max_right ..),?_⟩
      have eq : P.Q.card = (P.press y).Q.card+1 := (card_erase_add_one hq).symm
      have hp : (P.press y).P.card ≤ P.P.card+1 := card_insert_le ..
      rw [eq,Nat.mul_add,Nat.mul_one] at hb
      exact (card_le_card (filter_subset ..)).trans (hp.trans (Nat.add_le_add_right hb 1))
    · exact False.elim (hold h'.1.1)

theorem Stored.L1 (r : P.Stored h β o) (hr : P.Regular β h) (hb : 2 ≤ β)
    (ht : P.Top y) (hp : β*P.Q.card < P.P.card)
    (hi : i ∈ P.active) (hl : P.c i < P.c y) :
    ∃ z ∈ P.P, P.c y < P.c z ∧ (∀ j ∈ P.P, j ≠ y → P.c z ≤ P.c j) ∧
      o z ⊆ P.Q ∧ (P.Q \ o z).card ≤ 1 := by
  obtain ⟨z,hz,hy,hm,_⟩ := hr.second hb ht ⟨i,ht.lower hi hl⟩ hp
  obtain ⟨hw,_,h⟩ := r z hz
  refine ⟨z,hz,hy,hm,hw,?_⟩
  have hs : P.P.erase y ⊆ P.below z := by
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨hj,hm j hj ne⟩
  have h1 := (card_le_card hs).trans h
  have h2 := card_erase_add_one ht.1
  have h3 := card_sdiff_add_card_eq_card hw
  by_contra! hn
  have h4 := Nat.mul_le_mul_left β (show (o z).card+2 ≤ P.Q.card by omega)
  rw [Nat.mul_add] at h4
  omega

end OFT.Pile

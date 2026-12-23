module

public import OFT.Saved

/-! L1 and the witness exclusion of L2, in the state immediately
after a push (or a decision to continue the top). -/
@[expose] public section

noncomputable section
namespace OFT.Pile
open Finset
open scoped Classical

variable {ι : Type} {s : Pile ι} {β : ℕ} {h : ι → ℤ} {y i j : ι}

theorem Top.lower (t : s.Top y) (hi : i ∈ s.active) (h : s.c i < s.c y) : i ∈ s.Q :=
  (mem_active.mp hi).resolve_left (fun e => h.not_ge (t.2 i e))

theorem Move.pressure (m : s.Move β y) (hi : i ∈ (s.press y).active)
    (hl : s.c i < s.c y) : β*(s.press y).Q.card < (s.press y).P.card := by
  have hq := (mem_press_Q.mp (m.top.lower hi hl)).2
  rcases m with hp|⟨ht,hb⟩
  · exact False.elim (hl.not_ge (hp.2.2.1 _ hq))
  have hh := hb.resolve_right (fun e => hl.not_ge (e _ hq))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (erase_subset ..)))
    (lt_of_lt_of_le hh (card_le_card (subset_insert ..)))

/-- All but at most one waiting entry have effective class strictly
above the running top whenever a lower job forces the threshold test. -/
theorem Regular.second (r : s.Regular β h) (hb : 2 ≤ β)
    (ht : s.Top y) (hq : s.Q.Nonempty) (hp : β*s.Q.card < s.P.card) :
    ∃ z ∈ s.P, s.c y < s.c z ∧ (∀ j ∈ s.P, j ≠ y → s.c z ≤ s.c j) ∧
      ∃ W : Finset ι, W ⊆ s.Q ∧ (∀ j ∈ W, s.c z ≤ h j) ∧ (s.Q \ W).card ≤ 1 := by
  have he : β ≤ β*s.Q.card := by
    simpa using Nat.mul_le_mul_left β (show 1 ≤ s.Q.card from card_pos.mpr hq)
  have hne : (s.P.erase y).Nonempty := by
    rw [←card_pos,card_erase_of_mem ht.1]
    omega
  obtain ⟨z,hz,hmin⟩ := (s.P.erase y).exists_min_image s.c hne
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  have hc : s.c y < s.c z := lt_of_le_of_ne (ht.2 z hz) fun e => hne (r.chain z hz _ ht.1 e.symm)
  obtain ⟨W,hw,hh,hw'⟩ := r.saved z hz
  have hs : s.P.erase y ⊆ s.below z := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_erase.mp hj).2,hmin _ hj⟩
  refine ⟨z,hz,hc,fun j hj hj' => hmin j (mem_erase.mpr ⟨hj',hj⟩),W,hw,hh,?_⟩
  have hsize := (card_le_card hs).trans hw'
  have hh' := card_erase_add_one ht.1
  have heq := card_sdiff_add_card_eq_card hw
  by_contra! hn
  have hmul := Nat.mul_le_mul_left β (show W.card+2 ≤ s.Q.card by omega)
  rw [Nat.mul_add] at hmul
  omega

theorem Regular.only (r : s.Regular β h) (hb : 2 ≤ β) (ht : s.Top y)
    (hp : β*s.Q.card < s.P.card) (hi : i ∈ s.active) (hl : s.c i < s.c y)
    (hj : j ∈ s.Q) (hh : h j ≤ s.c y) : j = i := by
  have hi' := ht.lower hi hl
  obtain ⟨_,_,hz,_,W,_,hw,hw'⟩ := r.second hb ht ⟨i,hi'⟩ hp
  have h₁ : i ∈ s.Q \ W := mem_sdiff.mpr
    ⟨hi',fun e => hl.not_ge (hz.le.trans ((hw _ e).trans (r.height _ hi')))⟩
  have h₂ : j ∈ s.Q \ W := mem_sdiff.mpr ⟨hj,fun e => hz.not_ge ((hw _ e).trans hh)⟩
  exact card_le_one.mp hw' j h₂ i h₁

theorem Regular.unique_low (r : s.Regular β h) (hb : 2 ≤ β)
    (m : s.Move β y) (hi : i ∈ s.active) (hl : s.c i < s.c y)
    (hj : j ∈ s.active) (hl' : s.c j < s.c y) : j = i := by
  rw [←m.live] at hi hj
  have hq := m.top.lower hj hl'
  exact (r.pressed m).only hb m.top (m.pressure hi hl) hi hl hq
    (((r.pressed m).height _ hq).trans hl'.le)

theorem Regular.witness (r : s.Regular β h) (hb : 2 ≤ β) (m : s.Move β y)
    (hj : j ∈ (s.press y).Q) (hw : s.boost h y j ≤ s.c y)
    (hi : i ∈ s.active) : s.boost h y j ≤ s.c i := by
  by_contra! hn
  rw [←m.live] at hi
  have hl := hn.trans_le hw
  have e := (r.pressed m).only hb m.top (m.pressure hi hl) hi hl hj hw
  subst i
  exact hn.not_ge ((r.pressed m).height _ hj)

end OFT.Pile

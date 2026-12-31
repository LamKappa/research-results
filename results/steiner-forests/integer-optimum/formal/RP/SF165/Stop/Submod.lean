import RP.SF165.Stop.Cells

/-! Adding one tree cut changes the peak sum by the smaller of the
two peaks it separates. The change decreases as more cuts are made. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

omit [DecidableEq I] in
theorem add_new (hb : B ⊆ A) (ha : Apart s R B) (hx : x ∈ A)
    (hm : ∀ v ∈ B, ¬Same s R v x) (p : V → ℚ) :
    (∑ v ∈ B, p v) + p x ≤ price s R A p := by
  have hn : x ∉ B := fun hh => hm _ hh (Same.refl _ _ _)
  have hu : Apart s R (insert x B) := by
    intro u hu v hv he
    rcases mem_insert.mp hu with rfl|hu₀
    · rcases mem_insert.mp hv with rfl|hv
      · rfl
      exact False.elim (hm _ hv he.symm)
    rcases mem_insert.mp hv with rfl|hv
    · exact False.elim (hm _ hu₀ he)
    exact ha _ hu₀ _ hv he
  rw [add_comm,← sum_insert hn]
  exact lower (insert_subset hx hb) hu _

theorem separated (hx : x ∈ A) (hy : y ∈ A) (hh : Same s R x y)
    (he : ¬(x ∈ s e ↔ y ∈ s e)) (p : V → ℚ) :
    min (p x) (p y) ≤ price s (insert e R) A p - price s R A p := by
  obtain ⟨B,hb,ha,hc⟩ := pick s R A p
  rw [← hc,le_sub_iff_add_le,add_comm]
  have ht := ha.more (subset_insert e R)
  by_cases h : ∀ v ∈ B, ¬Same s (insert e R) v x
  · exact (add_le_add le_rfl (min_le_left _ _)).trans (add_new hb ht hx h p)
  push Not at h
  obtain ⟨v,hv,hvx⟩ := h
  have hu : ∀ u ∈ B, ¬Same s (insert e R) u y := by
    intro u hu huy
    have h1 := (hvx.sub (subset_insert _ _)).trans
      (hh.trans (huy.sub (subset_insert _ _)).symm)
    have h2 := ha _ hv _ hu h1
    subst u
    exact he (hvx.symm.trans huy _ (mem_insert_self _ _))
  exact (add_le_add le_rfl (min_le_right _ _)).trans (add_new hb ht hy hu p)

theorem remove_one (hn : Nested s E) (hr : R ⊆ E) (he : e ∈ E)
    (hb : Apart s (insert e R) B) (hx : x ∈ B) (hy : y ∈ B)
    (hh : Same s R x y) (hxy : x ≠ y) : Apart s R (B.erase x) := by
  have hd : ¬(x ∈ s e ↔ y ∈ s e) := fun h => hxy (hb _ hx _ hy (hh.insert h))
  have hs (u : V) (hu : u ∈ B.erase x) (hux : Same s R u x) : u = y := by
    rcases split_pick hh hd hux with h|h
    · exact False.elim ((mem_erase.mp hu).1 (hb _ (mem_erase.mp hu).2 _ hx h))
    exact hb _ (mem_erase.mp hu).2 _ hy h
  intro u hu v hv huv
  by_cases h : u ∈ s e ↔ v ∈ s e
  · exact hb _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2 (huv.insert h)
  have h1 := same_block hn hr he huv hh h hd
  exact (hs u hu h1).trans (hs v hv (huv.symm.trans h1)).symm

theorem marginal (hn : Nested s E) (ht : T ⊆ E) (hr : R ⊆ T)
    (he : e ∈ E) (A : Finset V) (p : V → ℚ) :
    price s (insert e T) A p - price s T A p ≤
    price s (insert e R) A p - price s R A p := by
  obtain ⟨B,hb,ha,hc⟩ := pick s (insert e T) A p
  by_cases hd : Apart s T B
  · exact (sub_nonpos.mpr (hc.symm.trans_le (lower hb hd p))).trans
      (sub_nonneg.mpr (mono _ (subset_insert _ _) _ _))
  unfold Apart at hd
  push Not at hd
  obtain ⟨x,hx,y,hy,hh,hxy⟩ := hd
  have hed : ¬(x ∈ s e ↔ y ∈ s e) := fun h => hxy (ha _ hx _ hy (hh.insert h))
  refine le_trans ?_ (separated (hb hx) (hb hy) (hh.sub hr) hed p)
  apply le_min
  · have ha' := remove_one hn ht he ha hx hy hh hxy
    have h₁ := lower ((erase_subset x B).trans hb) ha' p
    linarith only [hc,h₁,add_sum_erase B p hx]
  have ha' := remove_one hn ht he ha hy hx hh.symm hxy.symm
  have h₁ := lower ((erase_subset y B).trans hb) ha' p
  linarith only [hc,h₁,add_sum_erase B p hy]

end
end R65.Stop.Cut

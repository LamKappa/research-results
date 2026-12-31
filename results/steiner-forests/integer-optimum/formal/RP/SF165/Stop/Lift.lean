import RP.SF165.Stop.Profit

/-! Reverse one layer of reduced prices. When a raised active point
belongs to a cell containing no true active point, that missing cell
pays one full additional layer. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

variable {L : Finset V} {D : Finset I}

omit [DecidableEq I] [DecidableEq V] in
theorem shift_peak (ha : 0 ≤ t) (A : Finset V) (p : V → ℚ) :
    peak (dropAll p t) A = max 0 (peak p A - t) := by
  apply le_antisymm
  · apply peak_le (le_max_left _ _)
    intro v hv
    exact (sub_le_sub (le_peak _ hv) le_rfl).trans (le_max_right _ _)
  apply max_le (peak_nn _ _)
  rw [sub_le_iff_le_add]
  apply peak_le (add_nonneg (peak_nn _ _) ha)
  intro v hv
  exact sub_le_iff_le_add.mp (le_peak (dropAll p t) hv)

omit [DecidableEq V] [DecidableEq I] in
theorem chosen (s : I → Finset V) (R : Finset I) (A : Finset V) (p : V → ℚ) :
    ∃ B ⊆ live A p, Apart s R B ∧ (∑ v ∈ B, p v) = price s R A p := by
  obtain ⟨J,hj,ha,he⟩ := pick s R A p
  have hL : live J p ⊆ live A p := filter_subset_filter _ hj
  have hY := ha.sub (live_sub J p)
  refine ⟨live J p,hL,hY,le_antisymm (lower ((live_sub J p).trans hj) hY _) ?_⟩
  rw [← he,live,sum_filter]
  exact sum_le_sum fun _ _ => by split; exact le_rfl; exact le_of_not_gt ‹_›

omit [DecidableEq V] in
theorem slide (h : Saturated s E R T D L) (hl : live A p ⊆ L) (t : ℚ) :
    ∃ B ⊆ live A p, Apart s T B ∧
      price s T A p ≤ price s R A (dropAll p t) + (B.card:ℚ)*t := by
  obtain ⟨B,hb,ha,he⟩ := chosen s T A p
  have h₁ : Apart s R B := fun _ hx _ hy hxy =>
    ha _ hx _ hy (h.before _ (hl (hb hx)) _ (hl (hb hy)) hxy)
  have h₂ := lower (hb.trans (live_sub A p)) h₁ (dropAll p t)
  rw [← he]
  refine ⟨B,hb,ha,?_⟩
  simp only [dropAll,sum_sub_distrib,sum_const,nsmul_eq_mul] at h₂
  exact sub_le_iff_le_add.mp h₂

omit [DecidableEq V] in
theorem slide_gain (h : Saturated s E R T D L) (hl : live A p ⊆ L)
    (ht : 0 ≤ t) (hp : t ≤ peak p A) (hw : ∀ i ∈ E, 0 ≤ cutPrice w t D i) :
    gain s A (dropAll p t) (cutPrice w t D) R ≤ gain s A p w T := by
  obtain ⟨B,hb,ha,he⟩ := slide h hl t
  have hd : (B.card:ℚ) ≤ ((T ∩ D).card:ℚ)+1 := by
    exact_mod_cast h.few B (hb.trans hl) ha
  unfold gain
  rw [shift_peak ht,max_eq_right (sub_nonneg.mpr hp)]
  linarith only [he,h.cost hw,mul_le_mul_of_nonneg_right hd ht]

theorem vacant_gain (h : Saturated s E R T D L) (hl : live A p ⊆ L)
    (ht : 0 ≤ t) (hp : t ≤ peak p A) (hw : ∀ i ∈ E, 0 ≤ cutPrice w t D i)
    (hx : x ∈ L) (hem : ∀ y ∈ live A p, ¬ Same s R y x) :
    gain s A (dropAll p t) (cutPrice w t D) R + t ≤ gain s A p w T := by
  obtain ⟨B,hb,ha,he⟩ := slide h hl t
  have hm : x ∉ B := fun hx' => hem x (hb hx') (Same.refl _ _ _)
  have hb' : Apart s T (insert x B) := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · rfl
    · exact False.elim (hem _ (hb hv') (huv.symm.sub h.sub))
    · exact False.elim (hem _ (hb hu') (huv.sub h.sub))
    exact ha _ hu' _ hv' huv
  have hd := h.few _ (insert_subset hx (hb.trans hl)) hb'
  rw [card_insert_of_notMem hm] at hd
  have hh : (B.card:ℚ) ≤ (T ∩ D).card := by exact_mod_cast Nat.le_of_succ_le_succ hd
  unfold gain
  rw [shift_peak ht,max_eq_right (sub_nonneg.mpr hp)]
  linarith only [he,h.cost hw,mul_le_mul_of_nonneg_right hh ht]

end
end R65.Stop.Cut

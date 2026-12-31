import RP.SF165.Ledger.Apportion

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

open R67.Era.Season
variable [prec : Season.Precision] {a : Season.Scene g P F h Y T}
    {i j : Mask D} {o : Occ V E}

variable {p : Finset V → D} {adj : Finset V → ℚ} {n f : Occ V E → ℚ}
   {A B : Finset (Finset V)} 


def several (g : Net V E D) (P F : Finset E) (U : Finset V) :=
  1 < (owners g P F (word g U)).card

def mingled (g : Net V E D) (P F : Finset E) (r : Era V E) (C : Finset V) :=
  (localRows g r C).filter (several g P F)

omit prec in
theorem different (hu : J ∈ owners g P F (word g U)) (hv : K ∈ owners g P F (word g U))
    (hne : J ≠ K) : several g P F U := by
  exact lt_of_not_ge fun h => hne (card_le_one.mp h _ hu _ hv)

omit prec in
theorem companion (hm : several g P F U) (_hj : J ∈ owners g P F (word g U)) :
    ∃ K ∈ owners g P F (word g U),J ≠ K := by
  by_contra! he
  exact hm.not_ge (card_le_one.mpr fun x hx y hy => (he x hx).symm.trans (he y hy))

omit prec in
theorem all_here (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (hj : J ∈ presentOwners g P F r C) (hw : (localRows g r C).card ≤ Era.count g P F r J) :
    traffic g P F r J = localRows g r C := eq_of_subset_of_card_le (rows_in hc hr hj) hw

omit prec in
theorem one_leader (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (hw : (localRows g r C).card ≤ 3) (hn : (mingled g P F r C).card = 0)
    (hj : J ∈ presentOwners g P F r C) :
    presentOwners g P F r C = {J} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨hj,?_⟩
  intro K hk
  by_contra hne
  have hi := card_union_add_card_inter (traffic g P F r J) (traffic g P F r K)
  have hu := (card_le_card (union_subset (rows_in hc hr hj) (rows_in hc hr hk))).trans hw
  have h₁ := present_two hj
  have h₂ := present_two hk
  unfold Era.count at h₁ h₂
  obtain ⟨U,hU⟩ := card_pos.mp (show 0 < (traffic g P F r J ∩ traffic g P F r K).card by omega)
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hU
  have hm : U ∈ mingled g P F r C := mem_filter.mpr ⟨rows_in hc hr hj h₁,
    different (mem_filter.mp h₂).2 (mem_filter.mp h₁).2 hne⟩
  exact (card_pos.mpr ⟨_,hm⟩).ne' hn

omit prec in
theorem two_cases (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (hw : (localRows g r C).card ≤ 3) (hu : U ∈ mingled g P F r C) :
    heavy g P F r U ∨ 2 ≤ (mingled g P F r C).card := by
  obtain ⟨hu,hm⟩ := mem_filter.mp hu
  by_cases he : ∀ J ∈ owners g P F (word g U),Era.count g P F r J=2
  · exact Or.inl ⟨hm,.inr he⟩
  right
  push Not at he
  obtain ⟨J,hj,hne⟩ := he
  obtain ⟨K,hk,hd⟩ := companion hm hj
  have h₁ := local_person hc hr hu hj
  have h₂ := local_person hc hr hu hk
  have ht := all_here hc hr h₁ (hw.trans (lt_of_le_of_ne (present_two h₁) (Ne.symm hne)))
  refine (present_two h₂).trans (card_le_card ?_)
  intro W hW
  have hw' := rows_in hc hr h₂ hW
  have hJ : W ∈ traffic g P F r J := ht.symm ▸ hw'
  exact mem_filter.mpr ⟨hw',different (mem_filter.mp hJ).2 (mem_filter.mp hW).2 hd⟩

omit prec in
theorem all_heavy (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (hw : (localRows g r C).card = 2) (he : 1 < (presentOwners g P F r C).card)
    (hu : U ∈ localRows g r C) : heavy g P F r U := by
  have ht : owners g P F (word g U) = presentOwners g P F r C := by
    apply (local_person hc hr hu).antisymm
    intro K hk
    have hK : U ∈ traffic g P F r K := by rw [all_here hc hr hk (hw.le.trans (present_two hk))];exact hu
    exact (mem_filter.mp hK).2
  refine ⟨ht.symm ▸ he,Or.inr ?_⟩
  intro K hk
  have hK := local_person hc hr hu hk
  rw [Era.count,all_here hc hr hK (hw.le.trans (present_two hK)),hw]

end
end R65.Ledger

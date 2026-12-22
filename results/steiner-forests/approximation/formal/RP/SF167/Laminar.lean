import RP.SF167.SplitRefine

namespace R67.Split
open Finset
noncomputable section
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]

omit [DecidableEq V] in
/-- Cardinality bound for a family of distinct nonempty nested shores. -/
theorem laminar (A : Finset V) (a0 : A.Nonempty) (C : Finset (Finset V))
    (ok : ∀ t ∈ C, t.Nonempty ∧ t ⊆ A) (nested : Nested id C) :
    C.card+1 ≤ 2*A.card := by
  classical
  induction A using Finset.strongInductionOn generalizing C with
  | _ A ih =>
    by_cases hh : (C.erase A).Nonempty
    · obtain ⟨B,hb,hm⟩ := exists_max_image _ card hh
      obtain ⟨hne,hb'⟩ := mem_erase.mp hb
      obtain ⟨hn,hs⟩ := ok B hb'
      have hba : B ⊂ A := ⟨hs,fun hu => hne (Subset.antisymm hs hu)⟩
      have hu : (A \ B).Nonempty := by
        obtain ⟨x,hx,hnx⟩ := (ssubset_iff_of_subset hs).mp hba
        exact ⟨x,mem_sdiff.mpr ⟨hx,hnx⟩⟩
      let L := (C.erase A).filter fun t => t ⊆ B
      let R := (C.erase A).filter fun t => ¬ t ⊆ B
      have hL : L ⊆ C := (filter_subset _ _).trans (erase_subset _ _)
      have hR : R ⊆ C := (filter_subset _ _).trans (erase_subset _ _)
      have hc (t : Finset V) (ht : t ∈ R) : t ⊆ A \ B := by
        obtain ⟨ht0,hnot⟩ := mem_filter.mp ht
        rcases nested _ (hR ht) _ hb' with h|h|h
        · exact (hnot h).elim
        · exact (hnot (eq_of_subset_of_card_le h (hm _ ht0)).symm.subset).elim
        · intro x hx
          exact mem_sdiff.mpr ⟨(ok _ (hR ht)).2 hx,disjoint_left.mp h hx⟩
      have left := ih B hba hn L (fun t ht => ⟨(ok t (hL ht)).1,(mem_filter.mp ht).2⟩)
        (nested.sub hL)
      have right := ih _ (sdiff_ssubset hs hn) hu R (fun t ht => ⟨(ok _ (hR ht)).1,hc t ht⟩)
        (nested.sub hR)
      have eq : L ∪ R = C.erase A := filter_union_filter_not_eq _ _
      have hsum := card_union_le L R
      rw [eq] at hsum
      have h0 : C.card ≤ (C.erase A).card+1 := by
        by_cases ha : A ∈ C
        · rw [card_erase_of_mem ha]; omega
        · rw [erase_eq_of_notMem ha]; omega
      rw [card_sdiff_of_subset hs] at right
      have h1 := card_le_card hs
      omega
    · have h1 : C.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have eq (t) (ht : t ∈ C) : t=A := by
          by_contra hn
          exact hh ⟨t,mem_erase.mpr ⟨hn,ht⟩⟩
        exact (eq _ hx).trans (eq _ hy).symm
      have hpos := card_pos.mpr a0
      omega

def side (s : I → Finset V) (A : Finset V) (i : I) := A ∩ s i

variable {s : I → Finset V} {E A0 : Finset I} {A : Finset V} {r : V}

omit [DecidableEq I] in
theorem restricted (h : Nested s E) (A : Finset V) :
    Nested id (E.image (side s A)) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases h _ hi _ hj with h'|h'|h'
  · exact .inl (inter_subset_inter (Subset.refl _) h')
  · exact .inr (.inl (inter_subset_inter (Subset.refl _) h'))
  · exact .inr (.inr (Disjoint.mono inter_subset_right inter_subset_right h'))

omit [DecidableEq I] in
theorem plain_count (hn : Nested s E) (hr : r ∈ A) (h0 : ∀ i ∈ E, r ∉ s i)
    (hs : ∀ i ∈ E, (side s A i).Nonempty) (hi : Set.InjOn (side s A) E) :
    E.card ≤ 2*(A.card-1) := by
  have hsub (i) (hei : i ∈ E) : side s A i ⊆ A.erase r := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun eq => h0 _ hei (eq ▸ hb),ha⟩
  rcases E.eq_empty_or_nonempty with he|⟨i,h⟩
  · subst E; simp
  have he := Nonempty.mono (hsub _ h) (hs _ h)
  have hh : ∀ t ∈ E.image (side s A), t.Nonempty ∧ t ⊆ A.erase r := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact ⟨hs j hj,hsub j hj⟩
  have h1 := laminar _ he _ hh (restricted hn A)
  rw [card_image_of_injOn hi,card_erase_of_mem hr] at h1
  omega
end
end R67.Split

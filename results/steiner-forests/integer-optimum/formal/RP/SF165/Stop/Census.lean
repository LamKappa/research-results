import RP.SF165.Stop.Nodes

/-! One count for the degree surplus and the last-leaf credit.
On each unoccupied one-child node exactly one vacancy is needed. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B S X Y U W : Finset V} {x y z r v : V} {e i j : I}
    {C : Finset (Finset V)}

def faint (C : Finset (Finset V)) (P : Finset V) :=
  C.filter fun U => U ∉ P.image (pos C) ∧ (sons C U).card = 1

def leaves (C : Finset (Finset V)) (P : Finset V) :=
  P.filter fun x => sons C (pos C x) = ∅

theorem counts (hc : Nested id C) (ht : S ∈ C) (hs : ∀ U ∈ C, U ⊆ S)
    (hY : Y ⊆ S) (hh : ∀ U ∈ C, ∃ x ∈ Y, x ∈ U) :
    C.card + 1 ≤ Y.card + (leaves C Y).card + (faint C Y).card := by
  let J := Y.image (pos C)
  let Q := (leaves C Y).image (pos C)
  have h0 (U) (hu : U ∈ C) : U.Nonempty := by
    obtain ⟨x,_,hx⟩ := hh U hu
    exact ⟨x,hx⟩
  have he (U) (hu : U ∈ C) : 2 ≤ (sons C U).card + (if U ∈ J then 1 else 0) +
      (if U ∈ Q then 1 else 0) + (if U ∈ faint C Y then 1 else 0) := by
    by_cases hn : sons C U = ∅
    · obtain ⟨x,hx,hU⟩ := hh U hu
      have h₁ : Inside C U x := (local_or_son hc hu hU).resolve_right (by simp [hn])
      have h₂ := pos_at hc hu h₁
      have hj : U ∈ J := mem_image.mpr ⟨x,hx,h₂⟩
      have hq : U ∈ Q := mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by rw [h₂,hn]⟩,h₂⟩
      rw [ite_eq_left hj,ite_eq_left hq];omega
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    by_cases hj : U ∈ J
    · rw [ite_eq_left hj];omega
    by_cases h1 : (sons C U).card = 1
    · have hf : U ∈ faint C Y := mem_filter.mpr ⟨hu,hj,h1⟩
      rw [ite_eq_left hf];omega
    omega
  have hu := sum_le_sum he
  have hj : J ⊆ C := image_subset_iff.mpr (fun _ hx => (pos_has hc ht (hY hx)).1)
  have hq : Q ⊆ C := (image_mono _ (filter_subset _ _)).trans hj
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_ite_mem,sum_ite_mem,sum_ite_mem,inter_eq_right.mpr hj,inter_eq_right.mpr hq,
    inter_eq_right.mpr (show faint C Y ⊆ C from filter_subset _ _)] at hu
  simp only [sum_const,smul_eq_mul,mul_one] at hu
  have hh₁ : J.card ≤ Y.card := card_image_le
  have hh₂ : Q.card ≤ (leaves C Y).card := card_image_le
  have hh₃ := count_sons hc h0 ht hs
  omega

structure Front (s : I → Finset V) (E : Finset I) (A Y : Finset V) (r : V) : Prop where
  nested : Nested s E
  live : Y ⊆ A
  head : r ∈ Y
  root : ∀ e ∈ E, r ∉ s e
  below : ∀ e ∈ E, ∃ y ∈ Y, y ∈ s e

namespace Front
variable (h : Front s E A Y r)
include h

omit [DecidableEq I] in
theorem populated (hu : U ∈ nodes s E A) : ∃ x ∈ Y, x ∈ U := by
  rcases mem_insert.mp hu with rfl|h'
  · exact ⟨_,h.head,h.live h.head⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp h'
  obtain ⟨x,hx,h₁⟩ := h.below e he
  exact ⟨x,hx,mem_inter.mpr ⟨h.live hx,h₁⟩⟩

omit [DecidableEq I] in
theorem root_internal (hr : E.Nonempty) :
    r ∉ leaves (nodes s E A) Y := by
  intro hh
  obtain ⟨e,he⟩ := hr
  have hl : side s A e ⊂ A :=
    ⟨inter_subset_left,fun h' => h.root _ he (mem_inter.mp (h' (h.live h.head))).2⟩
  obtain ⟨W,hw,_⟩ := catches
    (show side s A e ∈ nodes s E A from mem_insert_of_mem (mem_image_of_mem _ he)) hl
  have hem := (mem_filter.mp hh).2
  rw [root_pos h.nested (h.live h.head) h.root] at hem
  exact notMem_empty _ (hem ▸ hw)

omit [DecidableEq I] in
theorem bound (ht : Traces s E T A) (j : V) :
    T.card + 1 ≤ Y.card + (leaves (nodes s E A) ((Y.erase r).erase j)).card +
      (faint (nodes s E A) Y).card := by
  have hc := counts (ordered h.nested A) (top ..) (fun _ => within) h.live
    (fun _ hu => h.populated hu)
  rw [size ht (h.live h.head) h.root] at hc
  rcases E.eq_empty_or_nonempty with ht'|hne
  · have he : T ⊆ ∅ := ht' ▸ ht.sub
    have h0 : T=∅ := Subset.antisymm he (empty_subset _)
    have hy := card_pos.mpr (show Y.Nonempty from ⟨_,h.head⟩)
    rw [h0,card_empty];omega
  have hs : leaves (nodes s E A) Y ⊆
      insert j (leaves (nodes s E A) ((Y.erase r).erase j)) := by
    intro x hx
    by_cases hxy : x = j
    · exact mem_insert.mpr (.inl hxy)
    obtain ⟨hxY,hx'⟩ := mem_filter.mp hx
    have hx₀ : x ≠ r := fun he => h.root_internal hne (he ▸ hx)
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_erase.mpr ⟨hxy,mem_erase.mpr ⟨hx₀,hxY⟩⟩,hx'⟩)
  have hb := (card_le_card hs).trans (card_insert_le ..)
  omega

end Front

end
end R65.Stop.Cut

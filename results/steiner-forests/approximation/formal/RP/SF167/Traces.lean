import RP.SF167.Marked
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ}


omit [DecidableEq I] in
theorem extend_transversal (hb : B ⊆ A) (h : Apart s E B) :
    ∃ Y ⊆ A, B ⊆ Y ∧ Apart s E Y ∧ Represents s E A Y := by
  let P := A.powerset.filter fun T => B ⊆ T ∧ Apart s E T
  have hB : B ∈ P := mem_filter.mpr ⟨mem_powerset.mpr hb,Subset.refl _,h⟩
  obtain ⟨Y,hy,hbest⟩ := exists_max_image _ card (show P.Nonempty from ⟨B,hB⟩)
  obtain ⟨ha,hb',hY⟩ := mem_filter.mp hy
  have hya := mem_powerset.mp ha
  refine ⟨Y,hya,hb',hY,?_⟩
  intro x hx
  by_contra! h0
  have hx' : x ∉ Y := fun h => h0 _ h (Same.refl _ _ _)
  have hi : insert x Y ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hya),
      hb'.trans (subset_insert _ _),?_⟩
    intro a h₁ b h₂ he
    rcases mem_insert.mp h₁ with rfl|h₁' <;> rcases mem_insert.mp h₂ with rfl|h₂'
    · rfl
    · exact False.elim (h0 _ h₂' he)
    · exact False.elim (h0 _ h₁' he.symm)
    · exact hY _ h₁' _ h₂' he
  have hne := hbest _ hi
  rw [card_insert_of_notMem hx'] at hne
  omega

structure Traces (s : I → Finset V) (E D : Finset I) (A : Finset V) : Prop where
  sub : D ⊆ E
  unique : Set.InjOn (side s A) D
  covers : ∀ i ∈ E, ∃ j ∈ D, side s A j = side s A i

omit [DecidableEq I] in
theorem trace_exists (s : I → Finset V) (E : Finset I) (A : Finset V) :
    ∃ D, Traces s E D A := by
  have hs : Set.SurjOn (side s A) E ↑(E.image (side s A)) := by
    intro b hb
    obtain ⟨i,hi,he⟩ := mem_image.mp hb
    exact ⟨i,hi,he⟩
  obtain ⟨D,h1,h2,h3⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨D,h1,h2,fun i hi => mem_image.mp ?_⟩
  rw [h3]
  exact mem_image_of_mem _ hi

omit [DecidableEq I] in
theorem side_eq {j : I} (h : side s A i = side s A j) (hx : x ∈ A) :
    x ∈ s i ↔ x ∈ s j := by
  have h' : x ∈ side s A i ↔ x ∈ side s A j := by rw [h]
  simpa [side,hx] using h'

theorem Traces.marked (ht : Traces s E D A) (hm : M ⊆ E)
    (hw : Witnessed s E M A) : M ⊆ D := by
  intro i hi
  obtain ⟨x,hx,y,hy,h1,h2,h3⟩ := hw i hi
  obtain ⟨j,hj,he⟩ := ht.covers i (hm hi)
  by_cases eq : j=i
  · exact eq ▸ hj
  exact False.elim (h2 ((side_eq he hy).mp
    ((h3 _ (mem_erase.mpr ⟨eq,ht.sub hj⟩)).mp ((side_eq he hx).mpr h1))))

theorem Traces.count (ht : Traces s E D A) (hn : Nested s E)
    (hr : r ∈ A) (h0 : ∀ i ∈ E, r ∉ s i)
    (hs : ∀ i ∈ E, (side s A i).Nonempty) (hm : M ⊆ E) (hw : Witnessed s E M A)
    (hy : Represents s E A Y) : D.card + M.card ≤ 2*(Y.card-1) := by
  obtain ⟨v,hv,he⟩ := hy _ hr
  have hd : Represents s D A Y := by
    intro x hx
    obtain ⟨y,h,h'⟩ := hy _ hx
    exact ⟨y,h,h'.sub ht.sub⟩
  have hwd : Witnessed s D M Y := by
    intro i hi
    obtain ⟨x,hx,y,hy',h1,h2,h3⟩ := witness_move hm hw hy i hi
    refine ⟨x,hx,y,hy',h1,h2,h3.sub ?_⟩
    exact fun _ hj => mem_erase.mpr ⟨(mem_erase.mp hj).1,ht.sub (mem_erase.mp hj).2⟩
  exact marked_count (hn.sub ht.sub) hv
    (fun i hi h => h0 i (ht.sub hi) ((he _ (ht.sub hi)).mpr h))
    (fun i hi => side_preserved hd hi (hs i (ht.sub hi))) (side_inj hd ht.unique)
    (ht.marked hm hw) hwd

end
end R67.Split

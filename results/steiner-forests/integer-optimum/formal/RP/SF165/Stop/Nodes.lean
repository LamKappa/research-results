import RP.SF165.Stop.Children
import RP.SF167.Traces

/-! A point of a raised live split system occupies the lowest shore
containing it, or the root above all shores. Coincidence at this level
is exactly equality on the retained split IDs. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B S X Y U W : Finset V} {x y z r v : V} {e i j : I}
    {C : Finset (Finset V)}

def nodes (s : I → Finset V) (E : Finset I) (A : Finset V) :=
  insert A (E.image (side s A))

def pos (C : Finset (Finset V)) (x : V) :=
  if h : ∃ U ∈ C, Inside C U x then Classical.choose h else ∅

omit [DecidableEq V] in
theorem pos_has (hc : Nested id C) (hu : U ∈ C) (hx : x ∈ U) :
    pos C x ∈ C ∧ Inside C (pos C x) x := by
  have he := localize hc hu hx
  rw [pos,dite_eq_left he]
  exact Classical.choose_spec he

omit [DecidableEq V] in
theorem pos_at (hc : Nested id C) (hu : U ∈ C) (hx : Inside C U x) : pos C x = U := by
  obtain ⟨ha,hb⟩ := pos_has hc hu hx.1
  exact one_location ha hu hb hx

omit [DecidableEq I] in
theorem top (s : I → Finset V) (E : Finset I) (A : Finset V) :
    A ∈ nodes s E A := mem_insert_self _ _

omit [DecidableEq I] in
theorem within (h : X ∈ nodes s E A) : X ⊆ A := by
  rcases mem_insert.mp h with h|h
  · exact h.subset
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact inter_subset_left

omit [DecidableEq I] in
theorem ordered (hn : Nested s E) (A : Finset V) : Nested id (nodes s E A) := by
  intro U hu W hw
  rcases mem_insert.mp hu with rfl|h₁
  · exact .inr (.inl (within hw))
  rcases mem_insert.mp hw with rfl|h₂
  · exact .inl (within hu)
  exact restricted hn A _ h₁ _ h₂

omit [DecidableEq I] in
theorem same_of_pos (hn : Nested s E) (hx : x ∈ A) (hy : y ∈ A)
    (h : pos (nodes s E A) x = pos (nodes s E A) y) :
    Same s E x y := by
  have hx' := (pos_has (ordered hn A) (top ..) hx).2
  have hy' := (pos_has (ordered hn A) (top ..) hy).2
  rw [h] at hx'
  intro i hi
  have hu : side s A i ∈ nodes s E A := mem_insert_of_mem (mem_image_of_mem _ hi)
  exact ⟨fun hv => (mem_inter.mp (hx'.2 _ hu (mem_inter.mpr ⟨hx,hv⟩) hy'.1)).2,
    fun hv => (mem_inter.mp (hy'.2 _ hu (mem_inter.mpr ⟨hy,hv⟩) hx'.1)).2⟩

omit [DecidableEq I] in
theorem same_member (hx : x ∈ A) (hy : y ∈ A) (h : Same s E x y)
    (hu : U ∈ nodes s E A) : x ∈ U ↔ y ∈ U := by
  rcases mem_insert.mp hu with rfl|h₁
  · exact iff_of_true hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
  simp only [side,mem_inter,hx,hy,true_and,h _ hi]

omit [DecidableEq I] in
theorem pos_of_same (hn : Nested s E) (hx : x ∈ A) (hy : y ∈ A)
    (h : Same s E x y) : pos (nodes s E A) x = pos (nodes s E A) y := by
  obtain ⟨hu,hx'⟩ := pos_has (ordered hn A) (top ..) hx
  obtain ⟨hw,hy'⟩ := pos_has (ordered hn A) (top ..) hy
  exact Subset.antisymm (hx'.2 _ hw ((same_member hx hy h hw).mpr hy'.1))
    (hy'.2 _ hu ((same_member hx hy h hu).mp hx'.1))

omit [DecidableEq I] in
theorem root_pos (hn : Nested s E) (hr : r ∈ A) (hout : ∀ e ∈ E, r ∉ s e) :
    pos (nodes s E A) r = A := by
  apply pos_at (ordered hn A) (top ..)
  refine ⟨hr,?_⟩
  intro W hw hw'
  rcases mem_insert.mp hw with rfl|h
  · exact Subset.refl _
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact (hout e he (mem_inter.mp hw').2).elim

omit [DecidableEq I] in
theorem size (tr : Traces s E T A) (hr : r ∈ A) (hout : ∀ e ∈ E, r ∉ s e) :
    (nodes s E A).card = T.card + 1 := by
  have he : E.image (side s A) = T.image (side s A) :=
    Subset.antisymm (fun _ hu => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr (tr.covers _ hi)) (image_mono _ tr.sub)
  have ha : A ∉ E.image (side s A) := by
    intro h'
    obtain ⟨e,he',heq⟩ := mem_image.mp h'
    exact hout _ he' (mem_inter.mp (show r ∈ side s A e by rw [heq];exact hr)).2
  rw [nodes,card_insert_of_notMem ha,he,card_image_of_injOn tr.unique]

end
end R65.Stop.Cut

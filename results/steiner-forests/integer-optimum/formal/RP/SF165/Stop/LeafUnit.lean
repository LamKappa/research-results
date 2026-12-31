import RP.SF165.Stop.Census

/-! Characterize local cells by their actual set of retained split IDs.
A non-root leaf is separated by one trace. Each empty one-child node
still has at least one raised live point in it. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B S X Y U W : Finset V} {x y z r v : V} {e i j : I}
    {C : Finset (Finset V)}

omit [DecidableEq I] in
theorem proper_node (he : U ∈ nodes s E A) (hu : U ≠ A) :
    ∃ i ∈ E, side s A i = U := mem_image.mp ((mem_insert.mp he).resolve_left hu)

omit [DecidableEq I] in
theorem leaf_split (hn : Nested s E) (hr : r ∈ A) (hx : x ∈ A)
    (hf : ∀ e ∈ E, r ∉ s e) (hy : ¬Same s E x r)
    (hl : sons (nodes s E A) (pos (nodes s E A) x) = ∅) :
    ∃ i ∈ E, x ∈ s i ∧ ∀ y ∈ A, y ∈ s i → Same s E y x := by
  let C := nodes s E A
  have hc := ordered hn A
  obtain ⟨ht,hx'⟩ := pos_has hc (top ..) hx
  have hu : pos C x ≠ A := fun he => hy (same_of_pos hn hx hr
    (he.trans (root_pos hn hr hf).symm))
  obtain ⟨i,hi,he⟩ := proper_node ht hu
  have hxi : x ∈ side s A i := he.symm ▸ hx'.1
  refine ⟨i,hi,(mem_inter.mp hxi).2,?_⟩
  intro y hy hi'
  have hym : y ∈ pos C x := he ▸ (show y ∈ side s A i from mem_inter.mpr ⟨hy,hi'⟩)
  have h0 : Inside C (pos C x) y := (local_or_son hc ht hym).resolve_right (by simp [hl])
  exact same_of_pos hn hy hx (pos_at hc ht h0)

theorem single_child (hc : Nested id C) (hu : U ∈ C)
    (hh : (sons C U).card = 1) :
    ∃ W ∈ C, W ⊂ U ∧ ∀ x ∈ U, Inside C U x ↔ x ∉ W := by
  obtain ⟨W,hw⟩ := card_eq_one.mp hh
  have hs : W ∈ sons C U := by rw [hw];exact mem_singleton_self _
  obtain ⟨h1,h2,_⟩ := mem_filter.mp hs
  refine ⟨W,h1,h2,?_⟩
  intro x hx
  refine ⟨fun h => no_son h hs,fun h => ?_⟩
  rcases local_or_son hc hu hx with h'|⟨Y,hy,hxy⟩
  · exact h'
  rw [hw] at hy
  exact False.elim (h (mem_singleton.mp hy ▸ hxy))

theorem thin_node (hc : Nested id C) (hu : U ∈ faint C Y) :
    ∃ x, Inside C U x ∧ x ∉ Y := by
  obtain ⟨hU,h1,h2⟩ := mem_filter.mp hu
  obtain ⟨W,_,h₁,h₂⟩ := single_child hc hU h2
  obtain ⟨x,hx,hn⟩ := (ssubset_iff_of_subset h₁.1).mp h₁
  have hi := (h₂ x hx).mpr hn
  exact ⟨x,hi,fun hy => h1 (mem_image.mpr ⟨x,hy,pos_at hc hU hi⟩)⟩

omit [DecidableEq I] in
theorem true_pos (hn : Nested s E) (ht : Y ⊆ A) (hrep : Represents s E B Y)
    (hx : x ∈ A) (hx' : x ∈ B) :
    pos (nodes s E A) x ∈ Y.image (pos (nodes s E A)) := by
  obtain ⟨y,hy,hxy⟩ := hrep x hx'
  exact mem_image.mpr ⟨y,hy,(pos_of_same hn hx (ht hy) hxy).symm⟩

end
end R65.Stop.Cut

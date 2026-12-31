import RP.SF165.Stop.LeafUnit
import RP.SF165.Stop.Twin

/-! A vacancy is charged only on its actual occupied raised class.
The two selected cuts agree on every true currently live point. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B S X Y U W : Finset V} {x y z r v : V} {e i j : I}
    {C : Finset (Finset V)}

omit [DecidableEq I] in
theorem vacant_iff (hn : Nested s E) (hs : Y ⊆ A) (hb : B ⊆ A)
    (hrep : Represents s E B Y) (hu : U ∈ faint (nodes s E A) Y)
    (hx : Inside (nodes s E A) U x) :
    ∀ v ∈ B, ¬Same s E v x := by
  intro v hv hsame
  obtain ⟨hU,hc,_⟩ := mem_filter.mp hu
  have h1 := true_pos hn hs hrep (hb hv) hv
  have h₂ := pos_of_same hn (hb hv) (within hU hx.1) hsame
  rw [h₂,pos_at (ordered hn A) hU hx] at h1
  exact hc h1

omit [DecidableEq I] in
theorem no_real (hn : Nested s E) (hs : Y ⊆ A) (hb : B ⊆ A)
    (hrep : Represents s E B Y) (hu : U ∈ faint (nodes s E A) Y)
    (hx : Inside (nodes s E A) U x) : x ∉ B :=
  fun hh => vacant_iff hn hs hb hrep hu hx x hh (Same.refl _ _ _)

omit [DecidableEq I] in
theorem two_directions (h : Front s E A Y r) (hb : B ⊆ A)
    (hrep : Represents s E B Y) (hu : U ∈ faint (nodes s E A) Y)
    (hx : Inside (nodes s E A) U x) : Twin s E B x := by
  obtain ⟨hU,h0,h1⟩ := mem_filter.mp hu
  have hU' : U ≠ A := fun he => h0 (mem_image.mpr ⟨r,h.head,
    (root_pos h.nested (h.live h.head) h.root).trans he.symm⟩)
  obtain ⟨e,he,he'⟩ := proper_node hU hU'
  obtain ⟨W,hw,hwu,hW⟩ := single_child (ordered h.nested _) hU h1
  have hw' : W ≠ A := fun e => hwu.2 ((within hU).trans e.symm.subset)
  obtain ⟨f,hf,hf'⟩ := proper_node hw hw'
  have hxe : x ∈ side s A e := he'.symm ▸ hx.1
  refine ⟨e,he,f,hf,(mem_inter.mp hxe).2,?_,?_,?_⟩
  · exact fun h' => ((hW x hx.1).mp hx) (hf' ▸ (show x ∈ side s A f from
      mem_inter.mpr ⟨(mem_inter.mp hxe).1,h'⟩))
  · intro v hv
    have hve : v ∈ s e ↔ v ∈ U := by rw [← he'];simp [side,hb hv]
    have hvf : v ∈ s f ↔ v ∈ W := by rw [← hf'];simp [side,hb hv]
    rw [hve,hvf]
    refine ⟨fun hu' => ?_,fun h' => hwu.1 h'⟩
    by_contra hn
    exact no_real h.nested h.live hb hrep hu ((hW _ hu').mpr hn) hv
  intro i hi hxi v hv hve
  have hu' : U ⊆ side s A i :=
    hx.2 _ (mem_insert_of_mem (mem_image_of_mem _ hi))
      (mem_inter.mpr ⟨(mem_inter.mp hxe).1,hxi⟩)
  exact (mem_inter.mp (hu' (he' ▸
    (show v ∈ side s A e from mem_inter.mpr ⟨hb hv,hve⟩)))).2

end
end R65.Stop.Cut

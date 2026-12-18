import RP.SF85.Arms
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


/-- The only two physical changes of a cut inside a forest. -/
structure PairJump (F : Finset E) (l : V → Bit) (i j : E) : Prop where
  first : i ∈ F
  second : j ∈ F
  distinct : i ≠ j
  in1 : g.jump l i ≠ 0
  in2 : g.jump l j ≠ 0
  span : ∀ e ∈ F, g.jump l e ≠ 0 → e=i ∨ e=j

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem PairJump.flip (hj : g.PairJump F l i j) : g.PairJump F l j i :=
  ⟨hj.second,hj.first,hj.distinct.symm,hj.in2,hj.in1,
    fun _ he h => (hj.span _ he h).symm⟩

omit [DecidableEq V] [Fintype V] in
theorem PairJump.path (hf : g.forest F) (hj : g.PairJump F l i j)
    (hw : g.walk F x y) :
    l x = l y ↔ (i ∈ g.path F x y ↔ j ∈ g.path F x y) := by
  have he : l x - l y =
      (if i ∈ g.path F x y then (1:Bit) else 0) +
      (if j ∈ g.path F x y then (1:Bit) else 0) := by
    rw [g.path_formula hf hw]
    have h : ∀ e ∈ g.path F x y, g.jump l e =
        (if i=e then (1:Bit) else 0) + (if j=e then (1:Bit) else 0) := by
      intro e he
      by_cases hi : i=e
      · subst e
        simp [hj.distinct.symm,(bit_cases _).resolve_left hj.in1]
      by_cases hj' : j=e
      · subst e
        simp [hj.distinct,(bit_cases _).resolve_left hj.in2]
      have h0 : g.jump l e = 0 := by
        by_contra hn
        exact (hj.span e (g.path_sub _ _ _ he) hn).elim (Ne.symm hi) (Ne.symm hj')
      simp [h0,hi,hj']
    rw [sum_congr rfl h,sum_add_distrib]
    simp
  rw [← sub_eq_zero,he]
  have h0 : (1:Bit)+1=0 := by decide
  split_ifs <;> simp_all only [add_zero,zero_add,one_ne_zero] <;> tauto

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem PairJump.avoid (hj : g.PairJump F l i j)
    (hs : Q ⊆ F) (hi : i ∉ Q) (hk : j ∉ Q) : g.closed Q l := by
  intro e he
  by_contra h
  rcases hj.span e (hs he) (sub_ne_zero.mpr h) with rfl|rfl
  · exact hi he
  exact hk he

omit [DecidableEq V] [Fintype V] in
theorem wood_jumps (ho : g.Wood P F H) (hp : g.closed P l)
    (hs : Q ⊆ F) (hw : g.width F l=2) (hw' : g.width Q l=2) :
    ∃ i ∈ Q, ∃ j ∈ Q, g.PairJump H l i j := by
  have he : g.crossingSet Q l = g.crossingSet F l :=
    eq_of_subset_of_card_le (filter_subset_filter _ hs) (hw.le.trans hw'.ge)
  obtain ⟨i,j,hn,hij⟩ := card_eq_two.mp hw'
  have hi : i ∈ g.crossingSet Q l := by simp [hij]
  have hj : j ∈ g.crossingSet Q l := by simp [hij]
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  obtain ⟨h3,h4⟩ := mem_filter.mp hj
  have hh : F ⊆ H := ho.unpaid.symm.subset.trans sdiff_subset
  refine ⟨_,h1,_,h3,hh (hs h1),hh (hs h3),hn,h2,h4,?_⟩
  intro e hem hn'
  have hf : e ∈ F := (mem_union.mp (ho.sub hem)).resolve_left
    (fun h0 => hn' (sub_eq_zero.mpr (hp e h0)))
  have hu : e ∈ g.crossingSet F l := mem_filter.mpr ⟨hf,hn'⟩
  simpa [← he,hij] using hu

end
end R85.Net


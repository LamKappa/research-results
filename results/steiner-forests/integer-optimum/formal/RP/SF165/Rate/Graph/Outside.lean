import RP.SF165.Rate.Graph.Steps
import RP.SF165.Rate.Graph.Four

namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h g e i : E} {Z U : Zone G h} {S : Finset V}

def spine (v : E → M) (h : E) := univ.filter fun i => i ∉ rim v h ∧ v i ∈ whole v h

theorem Code.spine_iff (c : Code G v) :
    g ∈ spine v h ↔ ∃ U : Zone G h, U.Bridge v g := by
  constructor
  · intro hg
    obtain ⟨hn,hu⟩ := (mem_filter.mp hg).2
    obtain ⟨U,hU⟩ := Zone.exists_block c hn
    exact ⟨U,hU,hu⟩
  rintro ⟨U,hU⟩
  exact mem_filter.mpr ⟨mem_univ _,Zone.inside_not c hU.1,hU.2⟩

theorem Gauges.outside (d : Gauges G v h) (c : Code G v) (hne : U ≠ Z) :
    ∃ f : M →ₗ[Bit] Bit, f (v h)=0 ∧
      (∀ r,∀ i ∈ Z.ports r,f (v i)=0) ∧
      ∀ D : Zone G h, ∀ i,D.Bridge v i → f (v i) = if D=U then 1 else 0 := by
  rcases Zone.apart c hne with he|he
  · have hl : ¬ Z.L ⊆ U.L := fun h => U.less.2 (he.trans h)
    have hr : ¬ Z.R ⊆ U.L := fun h => hl (Z.left_le.trans h)
    refine ⟨d.stepL U,d.root _,?_,fun D i hu => d.stepL_eval c D U hu⟩
    intro r i hi
    by_cases ht : i=h
    · subst i;exact d.root _
    cases r
    · obtain ⟨hs,hx⟩ := Zone.left_shore hi ht
      exact (d.on_wall c _ hs hx).trans (ite_eq_right hl)
    obtain ⟨hs,hx⟩ := Zone.right_shore hi ht
    exact (d.on_wall c _ hs hx).trans (ite_eq_right hr)
  have hr : ¬ U.R ⊆ Z.R := fun h => U.less.2 (h.trans he)
  have hl : ¬ U.R ⊆ Z.L := fun h => hr (h.trans Z.left_le)
  refine ⟨d.stepR U,d.root _,?_,fun D i hu => d.stepR_eval c D U hu⟩
  intro r i hi
  by_cases ht : i=h
  · subst i;exact d.root _
  cases r
  · obtain ⟨hs,hx⟩ := Zone.left_shore hi ht
    exact (d.on_wall c _ hs hx).trans (ite_eq_right hl)
  obtain ⟨hs,hx⟩ := Zone.right_shore hi ht
  exact (d.on_wall c _ hs hx).trans (ite_eq_right hr)

theorem Zone.blank_sum (Z : Zone G h) (c : Code G v) {f : M →ₗ[Bit] Bit}
    (hf : ∀ r,∀ i ∈ Z.ports r,f (v i)=0) (S : Finset V) :
    ∑ i ∈ Z.along S,f (v i) = 0 := by
  have hh := accounts c (inter_subset_left : Z.nodes ∩ S ⊆ Z.nodes)
  rw [Z.along_restrict] at hh
  rw [← map_sum,hh,map_add,map_sum,map_sum]
  rw [sum_eq_zero (fun _ hi => hf _ _ (Zone.mem_attached.mp hi).1),
    sum_eq_zero (fun _ hi => hf _ _ (Zone.mem_attached.mp hi).1),zero_add]

theorem no_outside (c : Code G v)
    (view : ∀ i ∈ G.cut S, i=h ∨ i ∈ Z.inside ∨ i ∈ spine v h) :
    ∀ i ∈ G.cut S, i=h ∨ i ∈ Z.inside := by
  intro i hi
  by_contra! hn
  have hb := ((view i hi).resolve_left hn.1).resolve_left hn.2
  obtain ⟨U,hU⟩ := c.spine_iff.mp hb
  have hu : U ≠ Z := fun e => hn.2 (e ▸ hU.1)
  obtain ⟨f,h₁,h₂,h₃⟩ := (c.gauges h).outside c hu
  have hsub : Z.along S ⊆ G.cut S := inter_subset_right
  have ht : ∑ j ∈ G.cut S \ Z.along S,f (v j) = 0 := by
    have hs := sum_sdiff hsub (f:=fun x => f (v x))
    have ht : ∑ i ∈ G.cut S, f (v i) = 0 := by rw [←map_sum,c.zero,map_zero]
    rw [Z.blank_sum c h₂ S,add_zero,ht] at hs
    exact hs
  rw [sum_eq_single i] at ht
  · rw [h₃ U i hU,ite_eq_left rfl] at ht
    exact one_ne_zero ht
  · intro j hj hn'
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
    rcases view j ha with he|he|he
    · subst j;exact h₁
    · exact (hb (Zone.mem_along.mpr ⟨he,ha⟩)).elim
    obtain ⟨D,hD⟩ := c.spine_iff.mp he
    rw [h₃ D j hD,ite_eq_right]
    intro e
    subst D
    exact hn' (Zone.bridge_unique c hD hU)
  intro hh
  exact (hh (mem_sdiff.mpr ⟨hi,fun h' => hn.2 (Zone.mem_along.mp h').1⟩)).elim

end
end R65.Rate.Graph

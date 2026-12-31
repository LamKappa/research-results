import RP.SF165.Rate.Graph.Rim

/-! Each boundary has a private linear coordinate. A relation supported
on the boundaries and h must use either both members of every wall or
neither. The separating maps are obtained for the actual row space. -/
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h i : E} {S T : Finset V}

theorem Code.detect (c : Code G v) (hs : Shore G h S) :
    ∃ f : M →ₗ[Bit] Bit, ∀ e ∈ rim v h, f (v e) = flag (wall G h S) e := by
  obtain ⟨a,b,hn,he⟩ := card_eq_two.mp hs.pair_card
  have hab := c.wall_sum hs
  rw [he,sum_pair hn] at hab
  let A := rim v h \ wall G h S
  have hx : v a ∉ rows v A := by
    intro hh
    obtain ⟨B,hB,hv⟩ := small_support hh
    have ha : a ∉ B := fun h => (mem_sdiff.mp (hB h)).2 (by rw [he]; simp)
    have hz : ∑ i ∈ insert a B,v i = 0 := by rw [sum_insert ha,hv,bits_add]
    obtain ⟨T,_,ht⟩ := c.cuts hz
    have hl : G.cut T ⊆ rim v h := by
      rw [ht]
      exact insert_subset (mem_rim.mpr (.inr ⟨b,hab⟩)) (hB.trans sdiff_subset)
    have hb := crossing_pair c hl hab (ht.symm ▸ mem_insert_self ..)
    rw [ht,mem_insert] at hb
    exact (mem_sdiff.mp (hB (hb.resolve_left (Ne.symm hn)))).2 (by rw [he];simp)
  obtain ⟨f,hf,h₀⟩ := separate hx
  have hh : f (v h) = 0 := h₀ _ (row_mem v (mem_sdiff.mpr
    ⟨mem_rim.mpr (.inl rfl),by simp⟩))
  have hb : f (v b) = 1 := by
    have z := congrArg f hab
    rw [map_add,hf,hh] at z
    exact (opposite.mp z).symm
  refine ⟨f,?_⟩
  intro e hm
  by_cases hx : e ∈ wall G h S
  · rw [flag,ite_eq_left hx]
    rw [he,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  rw [flag,ite_eq_right hx]
  exact h₀ _ (row_mem v (mem_sdiff.mpr ⟨hm,hx⟩))

structure Gauges (G : Ends V E) (v : E → M) (h : E) where
  coord : Finset V → M →ₗ[Bit] Bit
  exact_on : ∀ S,Shore G h S → ∀ e ∈ rim v h, coord S (v e) = flag (wall G h S) e

def Code.gauges (c : Code G v) (h : E) : Gauges G v h where
  coord S := if hS : Shore G h S then (c.detect hS).choose else 0
  exact_on S hS i hi := by
    rw [dite_eq_left hS]
    exact (c.detect hS).choose_spec i hi

namespace Gauges
variable (d : Gauges G v h)

def aggregate (P : Finset V → Prop) [DecidablePred P] :=
  ∑ S ∈ (shores G h).filter P,d.coord S

theorem root (P : Finset V → Prop) [DecidablePred P] : d.aggregate P (v h)=0 := by
  rw [aggregate,LinearMap.sum_apply]
  apply sum_eq_zero
  intro S hS
  rw [d.exact_on S (mem_shores.mp (mem_filter.mp hS).1) h (mem_rim.mpr (.inl rfl))]
  simp [flag]

theorem on_wall (c : Code G v) (P : Finset V → Prop) [DecidablePred P]
    (hs : Shore G h S) (hi : i ∈ wall G h S) :
    d.aggregate P (v i) = if P S then 1 else 0 := by
  have hr : i ∈ rim v h := mem_rim.mpr (.inr (c.wall_iff.mpr ⟨_,hs,hi⟩))
  rw [aggregate,LinearMap.sum_apply]
  calc
    _ = ∑ T ∈ (shores G h).filter P,if S=T then (1:Bit) else 0 := by
      apply sum_congr rfl
      intro T ht
      have hT := mem_shores.mp (mem_filter.mp ht).1
      rw [d.exact_on T hT i hr]
      by_cases eq : S=T
      · subst T; simp [flag,hi]
      have hn : i ∉ wall G h T := fun he => eq (c.same_wall hs hT hi he)
      simp [flag,hn,eq]
    _ = _ := by simp [hs]

end Gauges
end
end R65.Rate.Graph

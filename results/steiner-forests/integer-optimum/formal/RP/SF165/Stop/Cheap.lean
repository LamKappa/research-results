import RP.SF165.Stop.Profit

/-! Stabilize the actual edge costs, preserving the original full
peak. The tight deleted set witnesses the exact original loss. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

structure Cheap (s : I → Finset V) (E : Finset I) (A : Finset V) (p : V → ℚ)
    (c w : I → ℚ) (B : Finset I) : Prop where
  safe : Stable s E A p w
  bounds : ∀ i ∈ E, 0 ≤ w i ∧ w i ≤ c i
  sub : B ⊆ E
  tight : gain s A p w B = 0
  full : ∀ i ∈ E, i ∉ B → w i = c i

def bump (w : I → ℚ) (i : I) (t : ℚ) (j : I) :=
  w j + if j=i then t else 0

omit [DecidableEq V] in
theorem gain_bump (s : I → Finset V) (A : Finset V) (p : V → ℚ)
    (w : I → ℚ) (i : I) (t : ℚ) (R : Finset I) :
    gain s A p (bump w i t) R = gain s A p w R + if i ∈ R then t else 0 := by
  rw [gain,gain]
  unfold bump
  rw [sum_add_distrib,sum_ite_eq']
  ring

omit [DecidableEq V] in
theorem saturate_one (h : Stable s E A p w) {e : I} (he : e ∈ E)
    (hcost : w e ≤ c e) :
    ∃ t : ℚ, 0 ≤ t ∧ w e + t ≤ c e ∧ Stable s E A p (bump w e t) ∧
      (w e + t = c e ∨ ∃ B ⊆ E, e ∈ B ∧ gain s A p (bump w e t) B = 0) := by
  let ℱ := E.powerset.filter fun R => e ∈ R
  have hh : E ∈ ℱ := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl E),he⟩
  obtain ⟨B,hb,hmax⟩ := exists_max_image ℱ (gain s A p w) ⟨E,hh⟩
  obtain ⟨hb',he'⟩ := mem_filter.mp hb
  have hsub := mem_powerset.mp hb'
  let t := min (c e - w e) (-gain s A p w B)
  have h₁ : 0 ≤ t := le_min (sub_nonneg.mpr hcost) (neg_nonneg.mpr (h _ hsub))
  have h₂ : t ≤ c e - w e := min_le_left _ _
  have h₃ : t ≤ -gain s A p w B := min_le_right _ _
  refine ⟨t,h₁,by linarith only [h₂],?_,?_⟩
  · intro R hr
    rw [gain_bump]
    split
    next heR =>
      have hx := hmax R (mem_filter.mpr ⟨mem_powerset.mpr hr,heR⟩)
      linarith only [hx,h₃]
    rw [add_zero]
    exact h _ hr
  by_cases ht : c e - w e ≤ -gain s A p w B
  · left
    rw [show t = _ from min_eq_left ht]
    ring
  right
  refine ⟨B,hsub,he',?_⟩
  rw [gain_bump,ite_eq_left he',show t = _ from min_eq_right (le_of_not_ge ht)]
  exact add_neg_cancel _

theorem lowered (hn : Nested s E) (pc : ∀ i ∈ E, 0 ≤ c i) (A : Finset V) (p : V → ℚ) :
    ∃ w B, Cheap s E A p c w B := by
  have partial_result (S : Finset I) (hs : S ⊆ E) :
      ∃ w : I → ℚ, Stable s E A p w ∧ (∀ i ∈ E, 0 ≤ w i ∧ w i ≤ c i) ∧
        ∃ B ⊆ E, gain s A p w B = 0 ∧ ∀ i ∈ S, i ∉ B → w i = c i := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0,?_,fun i hi => ⟨le_rfl,pc i hi⟩,∅,empty_subset _,no_gain ..,
        by simp⟩
      intro R _
      rw [gain,sum_const_zero,zero_add]
      exact sub_nonpos.mpr (peak_lower ..)
    | @insert e S he ih =>
      obtain ⟨he',hS⟩ := insert_subset_iff.mp hs
      obtain ⟨w,hw,hb,B,hB,hg,hf⟩ := ih hS
      obtain ⟨t,ht,hc,hnew,hmark⟩ := saturate_one hw he' (hb _ he').2
      refine ⟨bump w e t,hnew,?_,?_⟩
      · intro i hi
        unfold bump
        split
        next eq =>
          subst i
          exact ⟨add_nonneg (hb _ he').1 ht,hc⟩
        rw [add_zero]
        exact hb _ hi
      have hB' : gain s A p (bump w e t) B = 0 := by
        apply le_antisymm (hnew _ hB)
        rw [gain_bump,hg,zero_add]
        split <;> first | exact ht | exact le_rfl
      have hnext (i) (hi : i ∈ S) (hni : i ∉ B) : bump w e t i = c i := by
        have hne : i ≠ e := fun heq => he (heq ▸ hi)
        rw [bump,ite_eq_right hne,add_zero,hf _ hi hni]
      rcases hmark with h|⟨W,hW,heW,htW⟩
      · refine ⟨B,hB,hB',?_⟩
        intro i hi hni
        rcases mem_insert.mp hi with rfl|hh
        · rw [bump,ite_eq_left rfl];exact h
        exact hnext _ hh hni
      refine ⟨B ∪ W,union_subset hB hW,?_,?_⟩
      · have hu := hnew.combine hn hB hW
        rw [hB',htW,add_zero] at hu
        exact le_antisymm (hnew _ (union_subset hB hW)) hu
      intro i hi hni
      exact hnext i ((mem_insert.mp hi).resolve_left (fun heq =>
        hni (mem_union_right _ (heq.symm ▸ heW)))) (fun hi' => hni (mem_union_left _ hi'))
  obtain ⟨w,hw,hb,B,hB,hg,hf⟩ := partial_result E (Subset.refl _)
  exact ⟨w,B,hw,hb,hB,hg,hf⟩

end
end R65.Stop.Cut

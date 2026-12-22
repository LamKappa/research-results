import RP.SF167.LimitedGraph

namespace R67.Guard
open Finset Submodule Binary
open scoped Classical
noncomputable section
variable {D E V : Type} [Fintype D] [DecidableEq E]
  {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {r x y : E} {a : D}

omit [Fintype D] [DecidableEq E] in
theorem orient_axis (hx : x ∈ F) (hy : y ∈ F) (h₁ : v x ≠ 0) (h₂ : v y ≠ 0)
    (he : v x + v y = v r) (ha : v r a ≠ 0) :
    axis F v r a x ∨ axis F v r a y := by
  by_cases h : v x a = 0
  · exact .inl ⟨hx,h₁,h,y,hy,by rw [← he,← add_assoc,twice,zero_add]⟩
  have hv : v y a = 0 := by
    have hl := congrFun he a
    rw [Pi.add_apply,(bit_cases _).resolve_left ha,(bit_cases _).resolve_left h] at hl
    exact add_left_cancel (hl.trans (add_zero _).symm)
  exact .inr ⟨hy,h₂,hv,x,hx,by rw [← he,add_comm (v x),← add_assoc,twice,zero_add]⟩

def targets (v : E → Mask D) (F : Finset E) (r : E) (S : Finset (Mask D)) :=
  ∀ z ∈ S, z ≠ 0 ∧ z ≠ v r ∧ (∃ i ∈ F, v i=z) ∧ (∃ j ∈ F,v j=v r-z)

def matchLabel (h : Mask D) (S : Finset (Mask D)) (x : Mask D) :=
  ∃ z ∈ S, x=z ∨ x=h-z

def Space (h : Mask D) (S : Finset (Mask D)) := one h ⊔ rows id S

theorem side_selection (hm : g.Minimal P F) (hr : g.Routing P F v)
    (ht : r ∈ F) {S : Finset (Mask D)} (hS : targets v F r S) :
    ∃ G ⊆ F, faithful (rows v G).mkQ (Space (v r) S) ∧
      ∀ i ∈ F, ∀ j ∈ F, v i + v j = v r →
        (rows v G).mkQ (v i)=0 ∨ (rows v G).mkQ (v j)=0 ∨ matchLabel (v r) S (v i) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (g.min_used hm hr ht)
  change v r a ≠ 0 at ha
  let A := F.filter fun x => axis F v r a x ∧ matchLabel (v r) S (v x)
  let G := F.filter fun x => axis F v r a x ∧ ¬matchLabel (v r) S (v x)
  have hf : faithful (rows v G).mkQ (one (v r) ⊔ rows v A) := by
    apply faithful_quotient hm hr ht ha
    · intro i hi
      rcases mem_union.mp hi with he|he <;> exact (mem_filter.mp he).2.1
    intro i hi j hj he
    exact (mem_filter.mp hj).2.2 (he ▸ (mem_filter.mp hi).2.2)
  have hg : ∀ x ∈ G, (rows v G).mkQ (v x)=0 := by
    intro i hi
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact row_mem _ hi
  refine ⟨G,filter_subset ..,hf.sub (sup_le le_sup_left (rows_le.mpr ?_)),?_⟩
  · intro z hz
    obtain ⟨h0,hn,⟨i,hi,h₁⟩,⟨j,hj,h₂⟩⟩ := hS _ hz
    have he : v i+v j=v r := by rw [h₁,h₂,add_comm,sub_add_cancel]
    have hv := orient_axis hi hj (h₁.symm ▸ h0)
      (by rw [h₂];exact sub_ne_zero.mpr (Ne.symm hn)) he ha
    have hl : rows v A ≤ one (v r) ⊔ rows v A := le_sup_right
    rcases hv with hu|hu
    · have h : i ∈ A := mem_filter.mpr ⟨hi,hu,z,hz,.inl h₁⟩
      change z ∈ _
      rw [← h₁]
      exact hl (row_mem v h)
    have h : j ∈ A := mem_filter.mpr ⟨hj,hu,z,hz,.inr h₂⟩
    have hr' := (show one (v r) ≤ one (v r) ⊔ rows v A from le_sup_left) (one_mem _)
    have hy := (one (v r) ⊔ rows v A).sub_mem hr' (hl (row_mem v h))
    rw [h₂,sub_sub_cancel] at hy
    exact hy
  intro i hi j hj he
  have h₁ := g.min_used hm hr hi
  have h₂ := g.min_used hm hr hj
  rcases orient_axis hi hj h₁ h₂ he ha with h|h
  · by_cases ht' : matchLabel (v r) S (v i)
    · exact .inr (.inr ht')
    exact .inl (hg _ (mem_filter.mpr ⟨hi,h,ht'⟩))
  by_cases ht' : matchLabel (v r) S (v j)
  · obtain ⟨z,hz,hz'⟩ := ht'
    have eq : v i=v r-v j := by rw [←he,add_sub_cancel_right]
    refine .inr (.inr ⟨z,hz,?_⟩)
    rcases hz' with h'|h'
    · exact .inr (by rw [eq,h'])
    exact .inl (by rw [eq,h',sub_sub_cancel])
  exact .inr (.inl (hg _ (mem_filter.mpr ⟨hj,h,ht'⟩)))

end
end R67.Guard

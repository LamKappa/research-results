import RP.SF167.TwinSelect

namespace R67.Guard
open Finset Submodule
open scoped Classical
noncomputable section
variable {D E V : Type} [DecidableEq D] [DecidableEq E]
  {g : Net V E D} {P F : Finset E} {v : E → Mask D}
  {r : E} {S : Finset (Mask D)} {R : Finset D}

def protectedSpace (h : Mask D) (S : Finset (Mask D)) := rows id (insert h S)
omit [DecidableEq D] in
theorem space_eq (h : Mask D) (S : Finset (Mask D)) : protectedSpace h S = Space h S :=
  rows_insert ..

theorem push_space {h : Mask D} {x : Mask D} (hx : x ∈ Space h S) :
    clip R x ∈ Space (clip R h) (S.image (clip R)) := by
  rw [← space_eq,protectedSpace] at *
  have ht : clip R x ∈ (rows id (insert h S)).map (clip R) := ⟨x,hx,rfl⟩
  rw [map_rows] at ht
  simp only [rows,Function.comp_id,Set.image_image,coe_insert,coe_image,Set.image_insert_eq,id_eq] at ht ⊢
  exact ht

omit [DecidableEq E] in
theorem target_clip (hs : targets v F r S) (hq : faithful (clip R) (Space (v r) S)) :
    targets (clip R ∘ v) (pool R F v) r (S.image (clip R)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hn,hh,⟨i,hi,he⟩,⟨j,hj,he'⟩⟩ := hs x hx
  have h₁ : x ∈ Space (v r) S :=
    (show rows id S ≤ Space (v r) S from le_sup_right) (row_mem id hx)
  have h₂ : v r ∈ Space (v r) S :=
    (show one (v r) ≤ Space (v r) S from le_sup_left) (one_mem _)
  have e₁ : clip R x ≠ 0 := fun h => hn (hq _ h₁ h)
  have e₂ : clip R (v r-x) ≠ 0 := fun h =>
    hh (sub_eq_zero.mp (hq _ ((Space (v r) S).sub_mem h₂ h₁) h)).symm
  refine ⟨e₁,?_,⟨i,mem_filter.mpr ⟨hi,he.symm ▸ e₁⟩,congrArg (clip R) he⟩,
    ⟨j,mem_filter.mpr ⟨hj,he'.symm ▸ e₂⟩,(congrArg (clip R) he').trans (map_sub ..)⟩⟩
  intro h; apply e₂
  exact (map_sub ..).trans (sub_eq_zero.mpr h.symm)

omit [DecidableEq E] in
theorem actual {i j : E} (hh : v i + v j=v r) (hi : i ∈ F) (hj : j ∈ F)
    (hu : ∀ x ∈ S, isolates F v (v r) x R ∧ isolates F v (v r) (v r-x) R)
    (h : matchLabel (clip R (v r)) (S.image (clip R)) (clip R (v i))) :
    matchLabel (v r) S (v i) := by
  obtain ⟨x,hx,hl⟩ := h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine ⟨_,hy,?_⟩
  rcases hl with h|h
  · exact .inl ((hu _ hy).1 _ hi _ hj hh ((clip_eq R).mp h))
  exact .inr ((hu _ hy).2 _ hi _ hj hh ((clip_eq R).mp (h.trans (map_sub ..).symm)))

omit [DecidableEq E] in
theorem in_pool {i : E} : i ∈ pool R F v ↔ i ∈ F ∧ clip R (v i) ≠ 0 := mem_filter

variable [Fintype D] [Fintype V] [DecidableEq V]
/-- The same linear operator is valid for all double crossings of h.
Its kernel contains every row supported off the chosen original names. -/
theorem shadow (hm : g.Minimal P F) (hr : g.Routing P F v) (ht : r ∈ F)
    (hs : targets v F r S) {Q : Finset D} (hq : faithful (clip Q) (Space (v r) S)) :
    ∃ R : Finset D, Q ⊆ R ∧ R.card ≤ Q.card+18*S.card ∧
      ∃ G ⊆ pool R F v,
        let L := (rows (clip R ∘ v) G).mkQ.comp (clip R)
        faithful L (Space (v r) S) ∧
        ∀ i ∈ F, ∀ j ∈ F, v i + v j = v r →
          L (v i)=0 ∨ L (v j)=0 ∨ matchLabel (v r) S (v i) := by
  obtain ⟨R,hR,hc,hu⟩ := protect hm hr ht S (fun x hx => ⟨(hs _ hx).1,(hs _ hx).2.1⟩) Q
  have he := preserve R hR hq
  have ht' : r ∈ pool R F v := in_pool.mpr ⟨ht,fun h => g.min_used hm hr ht
    (he _ ((show one (v r) ≤ Space (v r) S from le_sup_left) (one_mem _)) h)⟩
  obtain ⟨G,hG,hf,hg⟩ := side_selection (minimal R hm hr) (routing R hr) ht' (target_clip hs he)
  refine ⟨R,hR,hc,G,hG,?_⟩
  intro L
  refine ⟨fun x hx hz => he _ hx (hf _ (push_space hx) hz),?_⟩
  intro i hi j hj hh
  by_cases h₁ : clip R (v i) = 0
  · left;rw [show L (v i) = _ from LinearMap.comp_apply _ _ _,h₁,map_zero]
  by_cases h₂ : clip R (v j) = 0
  · right;left;rw [show L (v j) = _ from LinearMap.comp_apply _ _ _,h₂,map_zero]
  have ho : (clip R ∘ v) i + (clip R ∘ v) j = (clip R ∘ v) r :=
    (map_add (clip R) _ _).symm.trans (congrArg _ hh)
  rcases hg i (in_pool.mpr ⟨hi,h₁⟩) j (in_pool.mpr ⟨hj,h₂⟩) ho with e|e|e
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr (actual hh hi hj hu e))

end
end R67.Guard

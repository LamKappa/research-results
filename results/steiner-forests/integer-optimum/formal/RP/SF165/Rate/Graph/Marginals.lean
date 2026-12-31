import RP.SF165.Rate.Graph.Law

/-! An elementary finite separation argument. A convex family which
meets every closed orthant based at y contains y. Split one coordinate
at a time, retaining all the other inequalities under mixing. -/
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical

def toward (b : Bit) (x y : ℚ) : Prop := if b=0 then x ≤ y else y ≤ x

theorem center {x y z : ℚ} (h : x ≤ y) (h' : y ≤ z) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ t*x+(1-t)*z=y := by
  rcases (h.trans h').eq_or_lt with e|u
  · have h₀ := h.antisymm (h'.trans_eq e.symm)
    exact ⟨1,zero_le_one,le_rfl,by simp [h₀]⟩
  have hu := sub_pos.mpr u
  refine ⟨(z-y)/(z-x),div_nonneg (sub_nonneg.mpr h') hu.le,
    (div_le_one hu).mpr (sub_le_sub le_rfl h),?_⟩
  have he : (z-y)/(z-x)*(z-x)=z-y := div_mul_cancel₀ _ hu.ne'
  linarith only [he]

theorem toward_mix {b : Bit} {x y z t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : toward b x y) (hz : toward b z y) : toward b (t*x+(1-t)*z) y := by
  unfold toward at *
  split_ifs at hx hz ⊢
  · linarith only [mul_le_mul_of_nonneg_left hx ht,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left hx ht,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hu)]

theorem orthants {X I : Type} [Fintype I] {P : X → Prop} {x : X → I → ℚ} {y : I → ℚ}
    (h : ∀ b : I → Bit, ∃ p : Law X, p.Supports P ∧
      ∀ i, toward (b i) (p.avg (fun z => x z i)) (y i)) :
    ∃ p : Law X, p.Supports P ∧ ∀ i, p.avg (fun z => x z i) = y i := by
  have aux (A : Finset I) (b : I → Bit) :
      ∃ p : Law X, p.Supports P ∧
        (∀ i ∈ A, p.avg (fun z => x z i) = y i) ∧
        ∀ i ∉ A, toward (b i) (p.avg (fun z => x z i)) (y i) := by
    induction A using Finset.induction_on generalizing b with
    | empty =>
      obtain ⟨p,hp,h'⟩ := h b
      exact ⟨p,hp,by simp,fun i _ => h' i⟩
    | @insert j A hj ih =>
      obtain ⟨p,hp,eq,up⟩ := ih (Function.update b j 0)
      obtain ⟨q,hq,eg,lo⟩ := ih (Function.update b j 1)
      have hu : p.avg (fun z => x z j) ≤ y j := by simpa [toward] using up j hj
      have hl : y j ≤ q.avg (fun z => x z j) := by simpa [toward] using lo j hj
      obtain ⟨t,ht,ht',he⟩ := center hu hl
      refine ⟨p.mix q t ht ht',p.mix_support q t ht ht' hp hq,?_,?_⟩
      · intro i hi
        rw [Law.mix_avg]
        rcases mem_insert.mp hi with rfl|hi
        · exact he
        rw [eq i hi,eg i hi]
        ring
      intro i hi
      simp only [mem_insert,not_or] at hi
      rw [Law.mix_avg]
      exact toward_mix ht ht'
        (by simpa [Function.update_of_ne hi.1] using up i hi.2)
        (by simpa [Function.update_of_ne hi.1] using lo i hi.2)
  obtain ⟨p,hp,he,_⟩ := aux univ 0
  exact ⟨p,hp,fun i => he _ (mem_univ i)⟩

end
end R65.Rate.Graph

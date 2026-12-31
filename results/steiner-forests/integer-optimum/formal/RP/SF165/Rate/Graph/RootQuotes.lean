import RP.SF165.Rate.Graph.Quoted

/-! Every actual root pair either leaves a whole unit unused between
its two edges or identifies one of the actual sponsoring words. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r e f : E}
  {G : Ends X ↥A} {h i j k : ↥A} {W : Submodule Bit (Mask D)}
  {p : Selection G h} {x y z : Mask D} {Ask : Mask D → Prop}


theorem View.paired (a : View F s R r A G h) (hw : labels R s A h ∈ W)
    (p : Selection G h)
    (hx : Ledger.Card.exposed F s R x) (hy : Ledger.Card.exposed F s R y)
    (he : x+y=labels R s A h) (hn : x ∉ W) :
    (listing G R s h W p).limit x ∧ (listing G R s h W p).limit y := by
  have hn' := (stable hw he).not.mp hn
  obtain ⟨i,rfl⟩ := a.written hx hn
  obtain ⟨j,rfl⟩ := a.written hy hn'
  have hi : Free (labels R s A) h W i := ⟨⟨j,he⟩,hn⟩
  have hj : Free (labels R s A) h W j := ⟨⟨i,(add_comm ..).trans he⟩,hn'⟩
  exact ⟨hi.limit G p,hj.limit G p⟩

variable [Fintype D] {sp : Finset (Mask D)}

theorem View.anchored_indices (a : View F s R r A G h) (sp : Finset (Mask D))
    (he : labels R s A i+labels R s A j=labels R s A h) :
    let v := labels R s A
    let W := baseSpace R (sponsors R s r A h sp)
    1 ≤ (1-tariff G R s h (v i))+(1-tariff G R s h (v j)) ∧
      (1 ≤ down v h W (v i)+down v h W (v j) ∨
        ∃ z ∈ sp,v i=clip R z ∨ v j=clip R z) := by
  let v := labels R s A
  let W := baseSpace R (sponsors R s r A h sp)
  have hi : Buddy v h i := ⟨j,he⟩
  have hj : Buddy v h j := ⟨i,(add_comm ..).trans he⟩
  constructor
  · rw [a.tariff_wall hi,a.tariff_wall hj];norm_num
  by_cases ht : v i ∈ W
  · obtain ⟨z,hz,hz'⟩ := a.present (a.published sp) he ht
    have hn : z ≠ s r := by
      intro eq
      subst z
      rw [←a.anchor] at hz'
      obtain ⟨h₁,h₂,_⟩ := a.code.buddy_sep he
      exact hz'.elim (fun h => h₁ (a.code.unique h.symm)) (fun h => h₂ (a.code.unique h.symm))
    exact .inr ⟨z,(mem_filter.mp ((mem_insert.mp hz).resolve_left hn)).1,
      hz'.imp Eq.symm Eq.symm⟩
  have hu : v j ∉ W := (Zone.partners (a.published sp).root he).not.mp ht
  have h₁ : Free v h W i := ⟨hi,ht⟩
  have h₂ : Free v h W j := ⟨hj,hu⟩
  left
  rw [h₁.down_eq a.code,h₂.down_eq a.code]
  norm_num

theorem View.anchored (a : View F s R r A G h) (sp : Finset (Mask D)) (p : Selection G h)
    (hx : Actual (labels R s A) x) (hy : Actual (labels R s A) y)
    (he : x+y=labels R s A h) :
    let c := listing G R s h (baseSpace R (sponsors R s r A h sp)) p
    1 ≤ c.light x+c.light y ∧
      (1 ≤ c.dark x+c.dark y ∨ ∃ z ∈ sp,x=clip R z ∨ y=clip R z) := by
  let W := baseSpace R (sponsors R s r A h sp)
  let c := listing G R s h W p
  change 1 ≤ c.light x+c.light y ∧ (1 ≤ c.dark x+c.dark y ∨ _)
  have hz := listing_zero a W p
  have nn := listing_nonneg a W p
  rcases hx with hz'|⟨i,rfl⟩
  · subst x
    exact ⟨hz.1.ge.trans (le_add_of_nonneg_right (nn y).1),
      .inl (hz.2.ge.trans (le_add_of_nonneg_right (nn y).2.1))⟩
  rcases hy with hz'|⟨j,rfl⟩
  · subst y
    exact ⟨hz.1.ge.trans (le_add_of_nonneg_left (nn _).1),
      .inl (hz.2.ge.trans (le_add_of_nonneg_left (nn _).2.1))⟩
  exact a.anchored_indices sp he

end
end R65.Rate.Graph

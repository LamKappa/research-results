import ST.Addendum.FullModel
/-! Full columns over physical edge IDs. Remove a pendant vertex outside
the nominated set. Branching terminals, including extra terminals in a
cheapest connection, are handled separately. -/
namespace ST.Full
open KSum Physical
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T Q : Finset V} {F : Finset E} {x y : V} {e : E}

omit [DecidableEq V] [DecidableEq E] in
theorem Incident.order (h : Incident G e x) :
    ∃ y, G.ends e = (x,y) ∨ G.ends e = (y,x) := by
  rcases h with l | r
  · exact ⟨(G.ends e).2,.inl (by rw [←l])⟩
  · exact ⟨(G.ends e).1,.inr (by rw [←r])⟩

omit [DecidableEq V] in
theorem follow (he : e∈F) (p : G.ends e = (x,y) ∨ G.ends e = (y,x)) :
    Reach G F x y := .tail .refl ⟨e,by simp [active,he],p⟩

omit [DecidableEq V] in
theorem separated (tr : Tree G Q F) (he : e∈F)
    (p : G.ends e = (x,y) ∨ G.ends e = (y,x)) :
    ¬ Reach G (F.erase e) x y := by
  have h := tr.2.1 e he
  rcases p with a|a <;> rw [a] at h
  · exact h
  · exact fun r => h (rev r)

omit [DecidableEq V] in
theorem attached (tr : Tree G Q F) (he : e∈F) (p : Incident G e x) :
    ∀ v∈Q, Reach G F x v := by
  intro v hv
  obtain ⟨u,hu,k⟩ := tr.2.2.1 e he
  have g : Reach G F u x := by
    rcases p with r|r
    · exact r ▸ k
    rw [←r]
    exact k.trans (step he)
  exact (rev g).trans (tr.1 u hu v hv)

omit [DecidableEq V] in
theorem exists_incidence (h : Reach G F x y) (ne : x ≠ y) :
    ∃ e∈F, Incident G e x := by
  obtain ⟨w,e,he,hp⟩ := ((G.incident h).resolve_left ne).1
  have hf : e∈F := by simpa [active] using he
  refine ⟨e,hf,?_⟩
  rcases hp with l | r
  · exact .inl (congrArg Prod.fst l)
  · exact .inr (congrArg Prod.snd r)

omit [DecidableEq V] in
theorem remove_leaf (tr : Tree G Q F) (hx : Leaf G F x) (outside : x∉Q) :
    ∃ J, J ⊂ F ∧ spans G J Q := by
  obtain ⟨e,⟨he,i⟩,unique⟩ := hx
  obtain ⟨y,p⟩ := i.order
  have s := separated tr he p
  have at_y (v : V) (hv : v ∈ Q) : Reach G (F.erase e) y v := by
    have h := attached tr he i v hv
    rcases (Normalize.reach_split G he p s).mp h with k|k
    · obtain ⟨f,hf,meet⟩ := exists_incidence ((Normalize.reach_side_iff G).mp k)
        (by rintro rfl; exact outside hv)
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hf
      exact (ne (unique f ⟨mem,meet⟩)).elim
    exact (Normalize.reach_other_side_iff G s).mp k
  exact ⟨_,Finset.erase_ssubset he,fun a ha b hb => (rev (at_y a ha)).trans (at_y b hb)⟩

def Fork (G : Network V E) (T : Finset V) (F : Finset E) : Prop :=
  ∃ x∈T, ∃ e∈F, ∃ f∈F, e ≠ f ∧ Incident G e x ∧ Incident G f x

omit [DecidableEq V] [DecidableEq E] in
theorem single (no : ¬Fork G T F) (hv : x∈T) (he : e∈F) (p : Incident G e x) :
    Leaf G F x := by
  refine ⟨e,⟨he,p⟩,?_⟩
  intro f hf
  exact by_contra fun h => no ⟨x,hv,f,hf.1,e,he,h,hf.2,p⟩

theorem component (sub : Q ⊆ T) (two : 2≤Q.card) (tr : Tree G Q F)
    (no : ¬Fork G T F) (ends : ∀ v, Leaf G F v → v∈Q) : Component G T Q F := by
  refine ⟨sub,two,tr,fun v => ⟨ends v,?_⟩,?_⟩
  · intro hv
    obtain ⟨w,hw,n⟩ := Finset.exists_mem_ne (show 1 < Q.card from two) v
    obtain ⟨i,h,k⟩ := exists_incidence (tr.1 v hv w hw) n.symm
    exact single no (sub hv) h k
  intro v vt h
  rcases Finset.mem_union.mp h with k | r
  · rcases Finset.mem_union.mp k with q | l
    · exact q
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp l
    exact ends v (single no vt hi (.inl eq))
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp r
  exact ends v (single no vt hi (.inr eq))

end ST.Full

import RP.SF165.Rate.Graph.Twin

/-! Quotient patterns from the two actual crossed edges. In the bridge
case where exactly one side is designated, the only available spare
wall belongs to the other person. Its prior charge must be reserved. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r a b : E}
  {G : Ends X ↥A} {h i : ↥A} {W : Submodule Bit (Mask D)}
  {Ask : Mask D → Prop} {p : Selection G h}

theorem View.from_edge (q : View F s R r A G h) (ha : a ∈ F) :
    clip R (s a)=0 ∨ ∃ j : ↥A,labels R s A j=clip R (s a) := by
  by_cases he : clip R (s a)=0
  · exact .inl he
  exact .inr (q.represented _ (in_pool.mpr ⟨ha,he⟩))

theorem View.resolve (q : View F s R r A G h) (hi : i ≠ h) (hn : ¬Buddy (labels R s A) h i)
    (ha : a ∈ F) (hb : b ∈ F)
    (he : clip R (s a)+clip R (s b)+labels R s A i=labels R s A h) :
    RootPair (labels R s A) h i (clip R (s a)) (clip R (s b)) ∨
    ∃ j k : ↥A,labels R s A j=clip R (s a) ∧ labels R s A k=clip R (s b) ∧
      j ≠ h ∧ k ≠ h ∧ labels R s A j+labels R s A k+labels R s A i=labels R s A h := by
  have aux {x y : Mask D} (ha' : x=0 ∨ ∃ j : ↥A,labels R s A j=x)
      (hx : x+y+labels R s A i=labels R s A h) : y ≠ 0 := by
    intro hy
    rw [hy,add_zero] at hx
    rcases ha' with ht|⟨j,ht⟩
    · rw [ht,zero_add] at hx
      exact hi (q.code.unique hx)
    exact hn ⟨j,by rw [ht,add_comm,hx]⟩
  obtain ⟨j,hj⟩ := (q.from_edge ha).resolve_left
    (aux (q.from_edge hb) (by rw [add_comm (clip R (s b)),he]))
  obtain ⟨k,hk⟩ := (q.from_edge hb).resolve_left (aux (q.from_edge ha) he)
  rw [←hj,←hk] at he ⊢
  by_cases h₁ : j=h
  · subst j
    rw [add_assoc] at he
    have hz := add_left_cancel (he.trans (add_zero _).symm)
    exact .inl (.inl ⟨rfl,opposite.mp hz⟩)
  by_cases h₂ : k=h
  · subst k
    rw [add_comm (labels R s A j),add_assoc] at he
    have hz := add_left_cancel (he.trans (add_zero _).symm)
    exact .inl (.inr ⟨opposite.mp hz,rfl⟩)
  exact .inr ⟨j,k,rfl,rfl,h₁,h₂,he⟩

theorem View.double (q : View F s R r A G h) (hw : labels R s A h ∈ W)
    (ho : Orders G (labels R s A) h W Ask p)
    (hi : labels R s A i ∉ whole (labels R s A) h)
    (ha : a ∈ F) (hb : b ∈ F)
    (he : clip R (s a)+clip R (s b)+labels R s A i=labels R s A h) :
    Double G (labels R s A) h W p i (clip R (s a)) (clip R (s b)) := by
  rcases q.resolve (nonroot (h_mem _ _) hi) (fun ht => hi ht.in_whole) ha hb he with
    ht|⟨j,k,hj,hk,h₁,h₂,hs⟩
  · exact .inl ht
  rw [←hj,←hk]
  exact q.code.double_class hw ho hi h₁ h₂ hs

theorem View.bridge_double (q : View F s R r A G h) (hw : labels R s A h ∈ W)
    (hi : i ∈ spine (labels R s A) h) (hn : labels R s A i ∉ W)
    (ha : a ∈ F) (hb : b ∈ F)
    (he : clip R (s a)+clip R (s b)+labels R s A i=labels R s A h) :
    BridgeDouble (labels R s A) h W i (clip R (s a)) (clip R (s b)) := by
  have hx := (mem_filter.mp hi).2.1
  rcases q.resolve (nonroot hw hn) (fun ht => hx (mem_rim.mpr (.inr ht))) ha hb he with
    ht|⟨j,k,hj,hk,h₁,h₂,hs⟩
  · exact .inl ht
  rw [←hj,←hk]
  exact q.code.bridge_class hw hi hn h₁ h₂ hs

end
end R65.Rate.Graph

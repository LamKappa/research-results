import RP.SF165.Rate.Graph.Quoted

/-! The three-person certificate is a consequence of the real graph
classification, with the same selections for every triple. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r e f : E}
  {G : Ends X ↥A} {h i j k : ↥A} {W : Submodule Bit (Mask D)}
  {p : Selection G h} {x y z : Mask D} {Ask : Mask D → Prop}


theorem View.quoted_triple (a : View F s R r A G h)
    (ht : Triple G (labels R s A) h W p i j k) :
    (listing G R s h W p).triple (labels R s A i) (labels R s A j) (labels R s A k) := by
  rcases ht with ht|ht|ht|ht|ht|ht|ht
  · exact .inl ⟨a.strong W p ht.1,a.strong W p ht.2.1,a.strong W p ht.2.2⟩
  · exact .inr (.inl ⟨ht.1.limit G p,a.credit ht.2.1,a.credit ht.2.2⟩)
  · exact .inr (.inr (.inl ⟨a.credit ht.1,ht.2.1.limit G p,a.credit ht.2.2⟩))
  · exact .inr (.inr (.inr (.inl ⟨a.credit ht.1,a.credit ht.2.1,ht.2.2.limit G p⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨a.span p ht.1,ht.2.1.limit G p,ht.2.2.limit G p⟩))))
  · exact .inr (.inr (.inr (.inr (.inr
      (.inl ⟨ht.1.limit G p,a.span p ht.2.1,ht.2.2.limit G p⟩)))))
  exact .inr (.inr (.inr (.inr (.inr
    (.inr ⟨ht.1.limit G p,ht.2.1.limit G p,a.span p ht.2.2⟩)))))

theorem View.triple_quote (a : View F s R r A G h) (hw : labels R s A h ∈ W)
    (ho : Orders G (labels R s A) h W Ask p) (ha : Ask x) (hb : Ask y) (hd : Ask z)
    (hx : Ledger.Card.exposed F s R x) (hy : Ledger.Card.exposed F s R y)
    (hz : Ledger.Card.exposed F s R z) (h₁ : x ∉ W) (h₂ : y ∉ W) (h₃ : z ∉ W)
    (he : x+y+z=labels R s A h) :
    (listing G R s h W p).triple x y z := by
  obtain ⟨i,rfl⟩ := a.written hx h₁
  obtain ⟨j,rfl⟩ := a.written hy h₂
  obtain ⟨k,rfl⟩ := a.written hz h₃
  exact a.quoted_triple
    (a.code.triple hw ho h₁ h₂ h₃ he (fun _ => ha) (fun _ => hb) (fun _ => hd))

end
end R65.Rate.Graph

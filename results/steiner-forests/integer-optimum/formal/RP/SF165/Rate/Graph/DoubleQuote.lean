import RP.SF165.Rate.Graph.ProxyQuotes

/-! The pair need not have two full physical representatives. A
non-root double crossing of the other person is classified directly
from its two actual edge projections. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r e f : E}
  {G : Ends X ↥A} {h i j k : ↥A} {W : Submodule Bit (Mask D)}
  {p : Selection G h} {x y z : Mask D} {Ask : Mask D → Prop}


theorem View.quote_double (a : View F s R r A G h) (hw : labels R s A h ∈ W)
    (ho : Orders G (labels R s A) h W Ask p)
    (hz : Ledger.Card.exposed F s R z) (hn : z ∉ W) (he : e ∈ F) (hf : f ∈ F)
    (hs : clip R (s e)+clip R (s f)+z=labels R s A h)
    (hx : clip R (s e) ≠ labels R s A h) (hy : clip R (s f) ≠ labels R s A h) :
    let c := listing G R s h W p
    c.limit z ∨ c.joint z ∨ (2/3 ≤ c.light z ∧
      1/2 ≤ c.dark (clip R (s e))+c.dark (clip R (s f))) := by
  obtain ⟨i,rfl⟩ := a.written hz hn
  let v := labels R s A
  let x := clip R (s e)
  let y := clip R (s f)
  have noroot : ¬RootPair v h i x y :=
    fun ht => ht.elim (fun h => hx h.1) (fun h => hy h.2)
  by_cases hb : Buddy v h i
  · have ht : Free v h W i := ⟨hb,hn⟩
    exact .inl (ht.limit G p)
  right
  have hi : i ∉ rim v h := offwall (nonroot hw hn) hb
  have hl := a.outcome W p hi
  have hl' : FreeAt v h W x → 1/2 ≤ down v h W x+down v h W y :=
    fun h => cover_left h.down_le (down_range ..).1
  have hr' : FreeAt v h W y → 1/2 ≤ down v h W x+down v h W y :=
    fun h => cover_right (down_range ..).1 h.down_le
  by_cases hv : v i ∈ whole v h
  · have hsp : i ∈ spine v h := mem_filter.mpr ⟨mem_univ _,hi,hv⟩
    rcases a.bridge_double hw hsp hn he hf hs with ht|ht|ht|ht
    · exact (noroot ht).elim
    · exact .inr ⟨hl,hl' ht.1⟩
    · exact .inr ⟨hl,hr' ht.2⟩
    exact .inr ⟨hl,hl' ht.2.1⟩
  rcases a.double hw ho hv he hf hs with ht|ht|ht|ht|ht
  · exact (noroot ht).elim
  · exact .inl (a.credit (ht.joint a.code))
  · exact .inl (a.credit ht.1)
  · exact .inr ⟨hl,hl' ht⟩
  exact .inr ⟨hl,hr' ht⟩

end
end R65.Rate.Graph

import RP.SF165.Rate.Graph.Listing

namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r e f : E}
  {G : Ends X ↥A} {h i j k : ↥A} {W : Submodule Bit (Mask D)}
  {p : Selection G h} {x y z : Mask D} {Ask : Mask D → Prop}

theorem listing_nonneg (a : View F s R r A G h) (W : Submodule Bit (Mask D))
    (p : Selection G h) (x : Mask D) :
    0 ≤ (listing G R s h W p).light x ∧ 0 ≤ (listing G R s h W p).dark x ∧
    0 ≤ (listing G R s h W p).row x :=
  ⟨sub_nonneg.mpr (a.tariff_range x).2,(down_range ..).1,
    add_nonneg (mul_nonneg portion_range.1 (ordinary_range ..).1)
      (mul_nonneg (sub_nonneg.mpr portion_range.2) (joint_range ..).1)⟩

theorem listing_zero (a : View F s R r A G h) (W : Submodule Bit (Mask D))
    (p : Selection G h) :
    (listing G R s h W p).light 0=1 ∧ (listing G R s h W p).dark 0=1 := by
  simp only [listing,a.tariff_zero,sub_zero,down_zero,and_self]

theorem Free.limit (hi : Free (labels R s A) h W i) (G : Ends X ↥A) (p : Selection G h) :
    (listing G R s h W p).limit (labels R s A i) :=
  ⟨⟨i,rfl,hi.1⟩,FreeAt.down_le ⟨i,rfl,hi⟩⟩

theorem View.span (a : View F s R r A G h) (p : Selection G h)
    (hi : FreeBridge (labels R s A) h W i) :
    (listing G R s h W p).span (labels R s A i) := by
  simp only [Ledger.Card.span,listing,a.tariff_bridge hi.1,hi.down_eq]
  norm_num

theorem View.strong (a : View F s R r A G h)
    (W : Submodule Bit (Mask D)) (p : Selection G h) (hi : Strong G h i) :
    (listing G R s h W p).strong (labels R s A i) := by
  simp only [Ledger.Card.strong,listing,a.tariff_strong hi,
    outside_extra (hi.outside a.code),hi.extra]
  constructor <;> linarith

theorem View.credit (a : View F s R r A G h)
    (hi : Joint G (labels R s A) h W p i) :
    (listing G R s h W p).joint (labels R s A i) := by
  simp only [Ledger.Card.joint,listing,outside_extra hi.1]
  constructor
  · linarith only [a.tariff_joint hi]
  linarith only [mul_le_mul_of_nonneg_left hi.extra (sub_nonneg.mpr portion_range.2)]

theorem View.outcome (a : View F s R r A G h)
    (W : Submodule Bit (Mask D)) (p : Selection G h)
    (hi : i ∉ rim (labels R s A) h) :
    2/3 ≤ (listing G R s h W p).light (labels R s A i) := by
  simp only [listing]
  linarith only [a.tariff_solo hi]

theorem Proxy.quote (hx : Proxy (labels R s A) h W x) (G : Ends X ↥A)
    (p : Selection G h) :
    Cfg.portion/4 ≤ (listing G R s h W p).row x := by
  simp only [listing,hx.extra]
  have hn := mul_nonneg (sub_nonneg.mpr portion_range.2)
    (joint_range G (labels R s A) h W p x).1
  linarith only [hn]

theorem View.outside_word (a : View F s R r A G h)
    (hw : labels R s A h ∈ W) (p : Selection G h)
    (hx : Actual (labels R s A) x) (hn : x ∉ W) :
    (listing G R s h W p).limit x ∨ 2/3 ≤ (listing G R s h W p).light x := by
  rcases hx with ht|⟨i,rfl⟩
  · exact (hn (ht.symm ▸ zero_mem _)).elim
  by_cases hb : Buddy (labels R s A) h i
  · exact .inl (Free.limit ⟨hb,hn⟩ G p)
  exact .inr (a.outcome W p (offwall (nonroot hw hn) hb))

end
end R65.Rate.Graph

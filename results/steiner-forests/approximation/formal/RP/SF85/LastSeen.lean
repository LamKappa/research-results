import RP.SF85.DropArc
namespace R85.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


omit [Fintype E] [Fintype V] [DecidableEq V] in
omit [QCode V] in
theorem tag_some (hi : i ∈ tags d l) :
    ∃ o j r, l=o ++ j::r ∧ i ∈ (d.info j).keys := by
  induction l with
  | nil => simp [tags,allKeys] at hi
  | cons j l ih =>
    change i ∈ (d.info j).keys ∪ tags d l at hi
    rcases mem_union.mp hi with h|h
    · exact ⟨[],j,l,rfl,h⟩
    obtain ⟨o,j',r,h1,h2⟩ := ih h
    exact ⟨j::o,j',r,by simp [h1],h2⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
omit [QCode V] in
theorem tag_last (hvis : Visible P x (tags d l)) :
    ∃ o j r i, l=o ++ j::r ∧ i ∈ (d.info j).keys ∧
      g.walk P.material x (g.ask (a i center)).1 ∧ ¬Visible P x (tags d r) := by
  induction l with
  | nil => simp [tags,allKeys,Visible] at hvis
  | cons j l ih =>
    by_cases he : Visible P x (tags d l)
    · obtain ⟨o,j',r,i,h1,h2⟩ := ih he
      exact ⟨j::o,j',r,i,by simp [h1],h2⟩
    obtain ⟨i,hi,hh,hw⟩ := hvis
    change i ∈ (d.info j).keys ∪ tags d l at hi
    exact ⟨[],j,l,i,rfl,(mem_union.mp hi).resolve_right (fun h => he ⟨_,h,hh,hw⟩),hw,he⟩

omit [Fintype E] in
omit [QCode V] in
theorem ready_arc (hb : Book g a L S u h b t m d) (j : Γ) : 0 ≤ (d.info j).price :=
  (hb.action ∅ j).nn

theorem if_seen (hb : Book g a L S u h b t m d)
    (hx : Pinned g H P.material x) (he : Visible P x (tags d l)) :
    (shortcuts d u b P x l).head? ≠ none := by
  intro hn
  obtain ⟨o,j,r,i,h1,h2,h3,h4⟩ := tag_last he
  let v := (g.ask (a i center)).1
  let z := d.dst j
  let Q := via P x v z
  obtain ⟨ha,hc⟩ := paid_link ((hb.action H j).right i h2) h3 u
  have h5 := ha.seen_after hx (disjoint_empty_left _) h4 hb.pos
  have h6 := mul_nonneg hb.pos ha.pay_nn
  have h7 : bonus P x (tags d l) b=b := ite_eq_left he
  have hf : qualifies d u b P x l ((o,j,r),v) := by
    refine ⟨(Net.Band.Desk.can_test _ _ _ _).mpr ha.path,
      (Net.Band.Desk.can_test _ _ _ _).mpr (g.lift_walk h3 ha.sub),?_⟩
    change charge u P Q + bonus Q z (tags d r) b ≤
      d.fee o + (d.info j).price + bonus P x (tags d l) b + 4*b*joinsPaid P Q
    change charge u P Q ≤ b at hc
    change bonus Q z (tags d r) b ≤ b*joinsPaid P Q at h5
    change 0 ≤ b*joinsPaid P Q at h6
    linarith only [hc,h5,h6,h7,hb.cost_nn o,ready_arc hb j]
  have ht := in_shortcuts.mpr ⟨h1,hf⟩
  rw [List.head?_eq_none_iff.mp hn] at ht
  contradiction

theorem unseen (hb : Book g a L S u h b t m d) (hx : Pinned g H P.material x)
    (hn : (shortcuts d u b P x l).head? = none) :
    ¬Visible P x (tags d l) := fun he => if_seen hb hx he hn
end
end R85.Parcel.Dispatch


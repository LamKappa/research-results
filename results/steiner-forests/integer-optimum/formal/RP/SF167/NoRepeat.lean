import RP.SF167.LastSeen
namespace R67.Parcel.Dispatch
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


theorem expensive (hb : Book g a L S u h b t m d) (hx : Pinned g H P.material (d.src j))
    (hn : (shortcuts d u b P (d.src j) (j::l)).head? = none)
    (he : j::l=o ++ j'::r') (hi : i ∈ (d.info j).keys) (hi' : i ∈ (d.info j').keys) :
    d.fee o+(d.info j').price+
      2*b*joinsPaid P (via P (d.src j) (g.ask (a i center)).1 (d.dst j')) < 2*b := by
  let x := d.src j
  let v := (g.ask (a i center)).1
  let z := d.dst j'
  let Q := via P x v z
  have h1 := unseen hb hx hn
  have h2 : ¬Visible P x (tags d r') := by
    intro hv
    rw [he,tags_split] at h1
    exact h1 (hv.sub (subset_union_right.trans subset_union_right))
  obtain ⟨ha,hvia,hc⟩ := via_links ((hb.action H j).left i hi) ((hb.action H j').right i hi') P u
  have h3 := ha.seen_after hx (disjoint_empty_left _) h2 hb.pos
  have h4 := mul_nonneg hb.pos ha.pay_nn
  by_contra! h5
  have hf : qualifies d u b P x (j::l) ((o,j',r'),v) := by
    refine ⟨(Net.Band.Desk.can_test _ _ _ _).mpr ha.path,
      (Net.Band.Desk.can_test _ _ _ _).mpr hvia,?_⟩
    change charge u P Q + bonus Q z (tags d r') b ≤
      d.fee o + (d.info j').price + bonus P x (tags d (j::l)) b + 4*b*joinsPaid P Q
    change charge u P Q ≤ _ at hc
    change bonus Q z (tags d r') b ≤ b*joinsPaid P Q at h3
    change 0 ≤ b*joinsPaid P Q at h4
    change 2*b ≤ _+2*b*joinsPaid P Q at h5
    linarith only [hc,h3,h4,h5,bonus_nn P x (tags d (j::l)) hb.pos]
  have ht := in_shortcuts.mpr ⟨he,hf⟩
  change (shortcuts d u b P x (j::l)).head? = none at hn
  rw [List.head?_eq_none_iff.mp hn] at ht
  contradiction

theorem new_names (hb : Book g a L S u h b t m d) (hx : Pinned g H P.material (d.src j))
    (hn : (shortcuts d u b P (d.src j) (j::l)).head? = none) :
    Disjoint (d.info j).keys P.claims := by
  by_contra h0
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h0
  have h1 := unseen hb hx hn
  have h2 : ¬g.walk P.material (d.src j) (g.ask (a i center)).1 :=
    fun hw => h1 ⟨i,mem_union_left (tags d l) hi,hi',hw⟩
  obtain ⟨ha,hv,_⟩ := via_links ((hb.action H j).left i hi) ((hb.action H j).right i hi) P u
  have h3 := mul_le_mul_of_nonneg_left (ha.merged hx (P.hold i hi') h2 hv) hb.pos
  have h4 := expensive hb hx hn (o:=[]) (j':=j) (r':=l) rfl hi hi
  linarith only [h3,h4,hb.cost_nn [],ready_arc hb j]

theorem single_names (hb : Book g a L S u h b t m d)
    (hx : Pinned g H P.material (d.src j))
    (hn : (shortcuts d u b P (d.src j) (j::l)).head? = none)
    (hs : Spaced b ((j::l).map d.info)) :
    Disjoint (d.info j).keys (tags d l) := by
  by_contra h0
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h0
  obtain ⟨o,j',r',he,hj⟩ := tag_some hi'
  have h1 := hs [] (d.info j) (o.map d.info) (d.info j') (r'.map d.info)
    (by simp [he]) (fun hd => disjoint_left.mp hd hi hj)
  have h2 := expensive hb hx hn (o:=j::o) (j':=j') (r':=r') (by simp [he]) hi hj
  obtain ⟨ha,_,_⟩ := via_links ((hb.action H j).left i hi) ((hb.action H j').right i hj) P u
  have h3 : 2*b ≤ d.fee (j::o) + (d.info j').price := h1
  linarith only [h2,h3,mul_nonneg hb.pos ha.pay_nn]
end
end R67.Parcel.Dispatch

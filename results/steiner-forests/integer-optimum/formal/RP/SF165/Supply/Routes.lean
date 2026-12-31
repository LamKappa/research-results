import RP.SF165.Supply.Claim
import RP.SF167.RouteFind

/-! Constant-size windows are interpreted over the original ID. Every
crossing of a repeated ID goes via its remembered actual endpoint. A
previously unclaimed ID may use the normal center for this single jump. -/

/- DropArc -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel.Dispatch (Cut breaks size_breaks from_break tags fee_leg fee_split tags_split path_tail space_tail
  result found tag_some)
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


def qualifies (d : Device V I Γ) (u : I → ℚ) (b : ℚ)
    (P : Prefix g a H) (x : V) (l : List Γ) (cut : Cut Γ × V) :=
  let z := d.dst cut.1.2.1
  let R := via P x cut.2 z
  Net.Band.Desk.can g R.material x z ∧ Net.Band.Desk.can g R.material x cut.2 ∧
  charge u P R + bonus R z (tags d cut.1.2.2) b ≤
    d.fee cut.1.1 + (d.info cut.1.2.1).price + bonus P x (tags d l) b + 4*b*joinsPaid P R

instance qualified (d : Device V I Γ) (u : I → ℚ) (b : ℚ)
    (P : Prefix g a H) (x : V) (l : List Γ) (cut : Cut Γ × V) :
    Decidable (qualifies d u b P x l cut) := by unfold qualifies;infer_instance

def shortcuts (d : Device V I Γ) (u : I → ℚ) (b : ℚ)
    (P : Prefix g a H) (x : V) (l : List Γ) :=
  (breaks l ×ˢ (univ : Finset V).serial).filter fun j => decide (qualifies d u b P x l j)

theorem shortcut_count (d : Device V I Γ) (u : I → ℚ) (b : ℚ)
    (P : Prefix g a H) (x : V) (l : List Γ) :
    (shortcuts d u b P x l).length ≤ l.length * Fintype.card V := by
  unfold shortcuts
  apply (List.length_filter_le _ _).trans
  rw [List.length_product,size_breaks,length_serial,card_univ]

theorem in_shortcuts :
    ((o,j,r'),v) ∈ shortcuts d u b P x l ↔ l=o ++ j::r' ∧
      qualifies d u b P x l ((o,j,r'),v) := by
  simp only [shortcuts,List.mem_filter,List.mem_product,from_break,
    mem_serial,mem_univ,and_true,decide_eq_true_eq]
theorem through_pivot (hc : ((o,j,r'),v) ∈ shortcuts d u b P x l) :
    let Q := via P x v (d.dst j)
    g.walk Q.material x v ∧ g.walk Q.material v (d.dst j) := by
  have h1 := (Net.Band.Desk.can_test _ _ _ _).mp (in_shortcuts.mp hc).2.1
  have h2 := (Net.Band.Desk.can_test _ _ _ _).mp (in_shortcuts.mp hc).2.2.1
  exact ⟨h2,g.walk_trans (g.walk_symm h2) h1⟩


end
end R65.Supply.Sale.Dispatch

/- LastSeen -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel.Dispatch (Cut breaks size_breaks from_break tags fee_leg fee_split tags_split path_tail space_tail
  result found tag_some)
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


omit [Fintype E] [Fintype V] [DecidableEq V] in
omit [QCode V] in
theorem tag_last (hvis : Visible P x (tags d l)) :
    ∃ o j r i, l=o ++ j::r ∧ i ∈ (d.info j).keys ∧
      i ∈ P.claims ∧ g.walk P.material x (entry g a i (P.tag i)) ∧ ¬Visible P x (tags d r) := by
  induction l with
  | nil => simp [tags,allKeys,Visible] at hvis
  | cons j l ih =>
    by_cases he : Visible P x (tags d l)
    · obtain ⟨o,j',r,i,h1,h2⟩ := ih he
      exact ⟨j::o,j',r,i,by simp [h1],h2⟩
    obtain ⟨i,hi,hh,hw⟩ := hvis
    change i ∈ (d.info j).keys ∪ tags d l at hi
    exact ⟨[],j,l,i,rfl,(mem_union.mp hi).resolve_right (fun h => he ⟨_,h,hh,hw⟩),hh,hw,he⟩

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq I] in
omit [QCode V] in
theorem ready_arc (hb : Book g a L S u h b t m d) (j : Γ) : 0 ≤ (d.info j).price :=
  (hb.action ∅ j).nn

theorem if_seen (hb : Book g a L S u h b t m d)
    (hx : Pinned g H P.material x) (he : Visible P x (tags d l)) :
    (shortcuts d u b P x l).head? ≠ none := by
  intro hn
  obtain ⟨o,j,r,i,h1,h2,htg,h3,h4⟩ := tag_last he
  let v := (entry g a i (P.tag i))
  let z := d.dst j
  let Q := via P x v z
  obtain ⟨ha,hc⟩ := paid_link ((hb.action H j).right i h2 _ (P.valid i htg)) h3 u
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
end R65.Supply.Sale.Dispatch

/- NoRepeat -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel.Dispatch (Cut breaks size_breaks from_break tags fee_leg fee_split tags_split path_tail space_tail
  result found tag_some)
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


omit [Fintype E] [Fintype V] [DecidableEq V] [QCode V] in
theorem tag_valid (P : Prefix g a H) (i : I) : P.tag i ∈ (a i).choices := by
  by_cases hi : i ∈ P.claims
  · exact P.valid _ hi
  rw [P.blank _ hi]
  exact (a i).normal

theorem expensive (hb : Book g a L S u h b t m d) (hx : Pinned g H P.material (d.src j))
    (hn : (shortcuts d u b P (d.src j) (j::l)).head? = none)
    (he : j::l=o ++ j'::r') (hi : i ∈ (d.info j).keys) (hi' : i ∈ (d.info j').keys) :
    d.fee o+(d.info j').price+
      2*b*joinsPaid P (via P (d.src j) (entry g a i (P.tag i)) (d.dst j')) < 2*b := by
  let x := d.src j
  let v := (entry g a i (P.tag i))
  let z := d.dst j'
  let Q := via P x v z
  have h1 := unseen hb hx hn
  have h2 : ¬Visible P x (tags d r') := by
    intro hv
    rw [he,tags_split] at h1
    exact h1 (hv.sub (subset_union_right.trans subset_union_right))
  obtain ⟨ha,hvia,hc⟩ := via_links ((hb.action H j).left i hi _ (tag_valid P i)) ((hb.action H j').right i hi' _ (tag_valid P i)) P u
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
  have h2 : ¬g.walk P.material (d.src j) (entry g a i (P.tag i)) :=
    fun hw => h1 ⟨i,mem_union_left (tags d l) hi,hi',hw⟩
  obtain ⟨ha,hv,_⟩ := via_links ((hb.action H j).left i hi _ (tag_valid P i)) ((hb.action H j).right i hi _ (tag_valid P i)) P u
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
  obtain ⟨ha,_,_⟩ := via_links ((hb.action H j).left i hi _ (tag_valid P i)) ((hb.action H j').right i hj _ (tag_valid P i)) P u
  have h3 : 2*b ≤ d.fee (j::o) + (d.info j').price := h1
  linarith only [h2,h3,mul_nonneg hb.pos ha.pay_nn]
end
end R65.Supply.Sale.Dispatch

/- RouteMove -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel.Dispatch (Cut breaks size_breaks from_break tags fee_leg fee_split tags_split path_tail space_tail
  result found tag_some)
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


structure Turn (g : Net V E D) (a : I → Menu D) (H : Finset V) (Γ : Type) where
  target : V
  tail : List Γ
  reply : Receipt g a H

structure Move (g : Net V E D) (a : I → Menu D) (L S : Finset I) (u : I → ℚ) (b : ℚ)
    (d : Device V I Γ) (κ n : ℕ) (P : Prefix g a H) (x y : V) (l : List Γ)
    (r : Turn g a H Γ) : Prop where
  shorter : r.tail.length < l.length
  path : Path d r.target y r.tail
  spacing : Spaced b (r.tail.map d.info)
  paid : Advance P r.reply.out (L ∪ S) x r.target
  cost : charge u P r.reply.out + bonus r.reply.out r.target (tags d r.tail) b ≤
    d.fee l - d.fee r.tail + bonus P x (tags d l) b + 4*b*joinsPaid P r.reply.out
  budget : Bound P r.reply (L ∪ S) κ n

def attempt (d : Device V I Γ) (u : I → ℚ) (b : ℚ) (step : Γ → Action g a)
    (P : Prefix g a H) (x : V) (j : Γ) (l : List Γ) : Turn g a H Γ :=
  match (shortcuts d u b P x (j::l)).head? with
  | some ((_,i,r'),v) => ⟨d.dst i,r',⟨via P x v (d.dst i),0⟩⟩
  | none => ⟨d.dst j,l,step j H P⟩

theorem via_move (hpath : Path d x y l) (hs : Spaced b (l.map d.info))
    (hc : ((o,j,r'),v) ∈ shortcuts d u b P x l) (L S : Finset I) (κ n : ℕ) :
    Move g a L S u b d κ n P x y l ⟨d.dst j,r',⟨via P x v (d.dst j),0⟩⟩ := by
  obtain ⟨he,hcan,_,h1⟩ := in_shortcuts.mp hc
  have hw := (Net.Band.Desk.can_test _ _ _ _).mp hcan
  subst l
  let Q := via P x v (d.dst j)
  have ha : Advance P Q (L ∪ S) x (d.dst j) :=
    ⟨(subset_union_left.trans subset_union_left),Subset.refl _,subset_union_left,hw,fun _ _ => rfl⟩
  refine ⟨by simp; omega,path_tail hpath,space_tail hs,ha,?_,Bound.simple ha (Nat.zero_le _) _⟩
  change charge u P Q + bonus Q (d.dst j) (tags d r') b ≤
    d.fee (o ++ j::r') - d.fee r' + bonus P x (tags d (o ++ j::r')) b + 4*b*joinsPaid P Q
  rw [fee_split,← add_assoc,add_sub_cancel_right]
  exact h1

theorem first_move (hb : Book g a L S u h b t m d) (he : Works g a L u h d κ n step)
    (hpath : Path d (d.dst j) y l) (hs : Spaced b ((j::l).map d.info))
    (hx : Pinned g H P.material (d.src j))
    (hn : (shortcuts d u b P (d.src j) (j::l)).head? = none) :
    Move g a L S u b d κ n P (d.src j) y (j::l) ⟨d.dst j,l,step j H P⟩ := by
  have h0 := unseen hb hx hn
  obtain ⟨ha,hpay,hbudget⟩ := he j H P hx (new_names hb hx hn)
  have h1 : Disjoint (L ∪ (d.info j).keys) (tags d l) := by
    have h2 : Disjoint L (tags d l) := by
      clear hpath hs hn h0
      induction l with
      | nil => simp [tags,allKeys]
      | cons k l ih =>
        exact disjoint_union_right.mpr ⟨(hb.action H k).direct,ih⟩
    exact disjoint_union_left.mpr ⟨h2,single_names hb hx hn hs⟩
  have h3 : ¬Visible P (d.src j) (tags d l) := fun h => h0 (h.sub subset_union_right)
  have h4 := ha.seen_after hx h1 h3 hb.pos
  have h5 := mul_le_mul_of_nonneg_right hb.diff ha.pay_nn
  have h6 := mul_nonneg hb.pos ha.pay_nn
  have hsub : L ∪ (d.info j).keys ⊆ L ∪ S := union_subset_union (Subset.refl _) (hb.localKey _)
  refine ⟨Nat.lt_succ_self _,hpath,hs.drop,ha.allow hsub,?_,hbudget.allow hsub le_rfl⟩
  dsimp only
  rw [fee_leg,add_sub_cancel_right,show bonus P (d.src j) (tags d (j::l)) b = 0 from ite_eq_right h0]
  linarith only [hpay,h4,h5,h6]

theorem attempt_ok (hb : Book g a L S u h b t m d) (he : Works g a L u h d κ n step)
    (hpath : Path d x y (j::l)) (hs : Spaced b ((j::l).map d.info))
    (hx : Pinned g H P.material x) :
    Move g a L S u b d κ n P x y (j::l) (attempt d u b step P x j l) := by
  unfold attempt
  cases hn : (shortcuts d u b P x (j::l)).head? with
  | some a =>
    obtain ⟨⟨o,j',r'⟩,v⟩ := a
    have h : ((o,j',r'),v) ∈ shortcuts d u b P x (j::l) := List.mem_of_mem_head? (by simp [hn])
    exact via_move hpath hs h _ _ _ _
  | none =>
    cases hpath with
    | leg h ht =>
      subst x
      exact first_move hb he ht hs hx hn
end
end R65.Supply.Sale.Dispatch

/- RouteRun -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel.Dispatch (Cut breaks size_breaks from_break tags fee_leg fee_split tags_split path_tail space_tail
  result found tag_some)
variable {V E D I : Type} [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


def unfoldRoute (d : Device V I Γ) (u : I → ℚ) (b : ℚ) (step : Γ → Action g a) :
    ℕ → V → List Γ → Action g a
  | 0,_,_ => fun _ P => ⟨P,0⟩
  | _+1,_,[] => fun _ P => ⟨P,0⟩
  | fuel+1,x,j::l => fun H P =>
    let turn := attempt d u b step P x j l
    let e := unfoldRoute d u b step fuel turn.target turn.tail H turn.reply.out
    ⟨e.out,turn.reply.ticks + e.ticks⟩

theorem route_run (hb : Book g a L S u h b t m d) (he : Works g a L u h d κ n step)
    (hw : Path d x y l) (hs : Spaced b (l.map d.info))
    (hx : Pinned g H P.material x) (hsize : l.length ≤ fuel) :
    let e := unfoldRoute d u b step fuel x l H P
    Advance P e.out (L ∪ S) x y ∧
      charge u P e.out ≤ d.fee l + bonus P x (tags d l) b + 4*b*joinsPaid P e.out ∧
      Bound P e (L ∪ S) κ (n*fuel) := by
  induction fuel generalizing x P l with
  | zero =>
    have h0 := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsize)
    subst l;cases hw
    exact ⟨.nil _ _ _,by simp [charge,joinsPaid,Device.fee,bonus,Visible,tags,allKeys,unfoldRoute],
      Bound.simple (.nil P y _) (Nat.zero_le _) _⟩
  | succ fuel ih =>
    cases l with
    | nil =>
      cases hw
      exact ⟨.nil _ _ _,by simp [charge,joinsPaid,Device.fee,bonus,Visible,tags,allKeys,unfoldRoute],
        Bound.simple (.nil P y _) (Nat.zero_le _) _⟩
    | cons j l =>
      let turn := attempt d u b step P x j l
      have ht := attempt_ok hb he hw hs hx
      have hn : turn.tail.length ≤ fuel := Nat.le_of_lt_succ (ht.shorter.trans_le hsize)
      obtain ⟨ha,hc,hb⟩ := ih ht.path ht.spacing (ht.paid.pin hx) hn
      let e := unfoldRoute d u b step fuel turn.target turn.tail H turn.reply.out
      change Advance P e.out _ _ _ ∧ charge u P e.out ≤ _ + _ * joinsPaid P e.out ∧
        Bound P ⟨e.out,turn.reply.ticks+e.ticks⟩ _ _ _
      refine ⟨ht.paid.next ha,?_,?_⟩
      · rw [← charge_add _ _ turn.reply.out _,← joins_add _ turn.reply.out _]
        change charge u turn.reply.out e.out ≤ d.fee turn.tail +
          bonus turn.reply.out turn.target (tags d turn.tail) b + 4*b*joinsPaid turn.reply.out e.out at hc
        change Move _ _ _ _ _ _ _ _ _ _ _ _ _ turn at ht
        linarith only [hc,ht.cost]
      rw [Nat.mul_succ,Nat.add_comm (n*fuel) n]
      exact ht.budget.next hb

theorem cap_call (hb : Book g a L S u h b t m d) (he : Works g a L u h d κ n step)
    (hv : d.Valid (fun _ => none : Memory Γ m) x y f l) :
    Offers g a (L ∪ S) u x y (d.fee l) (4*b) κ (n*f)
      (unfoldRoute d u b step f x l) := by
  intro H P hx
  have hsp := hv.2.1.window.spread (hb.priced l) hb.tax hb.width
  obtain ⟨ha,hc,ht⟩ := route_run hb he hv.1 hsp hx hv.2.2
  have hb' : bonus P x (tags d l) b ≤ b := by
    unfold bonus
    split
    · exact le_rfl
    exact hb.pos
  exact ⟨ha,by linarith only [hc,hb',hb.pos],ht⟩
end
end R65.Supply.Sale.Dispatch

/- RouteTable -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
open R67.Parcel.Dispatch (Cut breaks size_breaks from_break tags fee_leg fee_split tags_split path_tail space_tail
  result found tag_some)
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E]
variable {Γ : Type} {d : Device V I Γ} {step : Γ → Action g a}
    {l o r' : List Γ} {j j' : Γ} {fuel : ℕ}


variable [Fintype Γ] [QCode Γ] [DecidableEq Γ]

def routeBy (d : Device V I Γ) (u : I → ℚ) (b : ℚ) (step : Γ → Action g a) (m f : ℕ) :
    Router g a :=
  let matrix := Net.Band.Desk.square univ.serial [] (result d m f)
  fun x y =>
    let l := matrix x y
    guard x y (d.fee l+4*b) (unfoldRoute d u b step f x l)

omit [QCode I] in
theorem routeBy_ok (hb : Book g a L S u h b t m d) (he : Works g a L u h d κ n step)
    (hf : 1 ≤ f)
    (hc : ∀ x y, g.walk univ x y → ∃ j, d.src j = x ∧ d.dst j = y) :
    Delivers g a (L ∪ S) u (4*b) (d.table m f) (κ+n*f) (routeBy d u b step m f) := by
  refine ⟨hb.desk hf hc,?_⟩
  intro x y hw
  obtain ⟨hv,hq⟩ := found m hf (hc _ _ hw)
  have hr := (cap_call hb he hv).guarded (mul_nonneg (by norm_num) hb.pos) hw
  rw [routeBy,Net.Band.Desk.square_eq (by simp)]
  rw [← hq]
  exact hr

def higher (S : Finset I) (q : V → V → ℚ) (u tax : I → ℚ)
    (h b : ℚ) (r n m f : ℕ) (rt : Router g a) : Router g a :=
  routeBy (device (pieces g a S q h b r n) u tax) u b (assigned q h b n rt) m f

theorem higher_ok {rt : Router g a} (hd : Delivers g a L u h q κ rt) (hs : Disjoint L S)
    (hb : 0 ≤ b) (hh : h ≤ 2*b) (ht : 0 ≤ t) (htax : ∀ i ∈ S, t ≤ tax i)
    (hm : 2*b ≤ (m:ℚ)*t) (hn : 1 ≤ n) (hf : 1 ≤ f)
    (hp : ∀ j ∈ pieces g a S q h b r n, ¬Bucket.negative u j) :
    Delivers g a (L ∪ S) u (4*b) (scan g a S q u tax h b r n m f) (κ+n*f)
      (higher S q u tax h b r n m f rt) := by
  have h1 := Bucket.nonnegative_board hd.desk hs tax hb hh ht htax hm r n hp
  have h2 := works_ok hd hs (fun i hi => ht.trans (htax i hi)) b r n
  apply routeBy_ok h1 h2 hf
  intro x y hx
  obtain ⟨z,_,he⟩ := ordinary_in (S:=S) (q:=q) (a:=a) (h:=h) (b:=b) r hn hx
  exact ⟨⟨(x,y,∅,z),he⟩,rfl,rfl⟩
end
end R65.Supply.Sale.Dispatch

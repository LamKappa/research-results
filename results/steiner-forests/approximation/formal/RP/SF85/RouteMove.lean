import RP.SF85.NoRepeat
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


structure Turn (g : Net V E D) (a : I → Pouch D) (H : Finset V) (Γ : Type) where
  target : V
  tail : List Γ
  reply : Receipt g a H

structure Move (g : Net V E D) (a : I → Pouch D) (L S : Finset I) (u : I → ℚ) (b : ℚ)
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
    ⟨(subset_union_left.trans subset_union_left),Subset.refl _,subset_union_left,hw⟩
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
end R85.Parcel.Dispatch


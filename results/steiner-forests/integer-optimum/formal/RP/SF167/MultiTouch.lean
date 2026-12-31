import RP.SF167.MultiGraph
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}


def Link (g : Net V E D) (x y : V) (b : ℚ) : Prop :=
  ∃ F, g.walk F x y ∧ p * g.bill F ≤ b

def Visible (P : Prefix g a H) (x : V) (S : Finset I) : Prop :=
  ∃ i ∈ S, i ∈ P.claims ∧ g.walk P.material x (g.ask (a i center)).1

instance visibleDec (P : Prefix g a H) (x : V) (B : Finset I) :
    Decidable (Visible P x B) := by unfold Visible;infer_instance

def bonus (P : Prefix g a H) (x : V) (S : Finset I) (b : ℚ) :=
  if Visible P x S then b else 0

omit [DecidableEq V] [Fintype V] in
theorem bonus_nn (P : Prefix g a H) (x : V) (S : Finset I) (hb : 0 ≤ b) :
    0 ≤ bonus P x S b := by unfold bonus; split <;> first | exact hb | exact le_rfl

omit [DecidableEq V] [DecidableEq I] [Fintype V] in
theorem Link.symm (h : Link g x y b) : Link g y x b := by
  obtain ⟨F,hw,he⟩ := h
  exact ⟨F,g.walk_symm hw,he⟩

omit [DecidableEq V] [DecidableEq I] [Fintype V] in
theorem Link.compose (h : Link g x y b) (hh : Link g y z c) : Link g x z (b+c) := by
  obtain ⟨F,hF,hb⟩ := h
  obtain ⟨G,hG,hc⟩ := hh
  refine ⟨F ∪ G,g.walk_trans (g.lift_walk hF subset_union_left)
    (g.lift_walk hG subset_union_right),?_⟩
  linarith only [hb,hc,mul_le_mul_of_nonneg_left (g.union_le F G) p_pos.le]

omit [DecidableEq V] [Fintype V] in
theorem Link.use (h : Link g v y b) (P : Prefix g a H) (u : I → ℚ)
    (hx : g.walk P.material x v) :
    ∃ Q, Advance P Q ∅ x y ∧ charge u P Q ≤ b := by
  obtain ⟨F,hw,he⟩ := h
  let Q : Prefix g a H := {
    material := P.material ∪ F
    claims := P.claims
    serve := fun i hi j => g.lift_walk (P.serve _ hi j) subset_union_left
    hold := fun i hi => (P.hold _ hi).push (g.walk_self _ _) subset_union_left }
  refine ⟨Q,⟨subset_union_left,Subset.refl _,subset_union_left,
    g.walk_trans (g.lift_walk hx subset_union_left) (g.lift_walk hw subset_union_right)⟩,?_⟩
  dsimp only [charge,debit,Q]
  linarith only [he,mul_le_mul_of_nonneg_left (g.union_le P.material F) p_pos.le]

omit [DecidableEq V] [Fintype V] in
theorem Advance.untouched (h : Advance P Q K x y) (hd : Disjoint K S) :
    ∀ i ∈ S, i ∈ Q.claims → i ∈ P.claims :=
  fun _ hi h' => (mem_union.mp (h.only h')).resolve_right (disjoint_right.mp hd hi)

theorem Advance.seen_after (h : Advance P Q K x y) (hx : Pinned g H P.material x)
    (hd : Disjoint K S) (h0 : ¬ Visible P x S) (hb : 0 ≤ b) :
    bonus Q y S b ≤ b * joinsPaid P Q := by
  unfold bonus
  split
  next hv =>
    obtain ⟨i,hi,hq,hc⟩ := hv
    have hp := h.untouched hd i hi hq
    have hne : ¬g.walk P.material x (g.ask (a i center)).1 := fun hw => h0 ⟨i,hi,hp,hw⟩
    have hle := h.merged hx (P.hold _ hp) hne (g.walk_trans h.path hc)
    exact le_mul_of_one_le_right hb hle
  · exact mul_nonneg hb h.pay_nn

omit [DecidableEq V] [Fintype V] in
theorem advance_visible (i : I) (hi : i ∈ S) (hp : i ∈ P.claims)
    (h : Link g x (g.ask (a i center)).1 b) (u : I → ℚ) :
    ∃ Q, Advance P Q ∅ x x ∧ charge u P Q ≤ b ∧ Visible Q x S := by
  obtain ⟨Q,ha,hb⟩ := h.use P u (g.walk_self P.material x)
  exact ⟨Q,⟨ha.sub,ha.keep,ha.only,g.walk_self _ _⟩,hb,i,hi,ha.keep hp,ha.path⟩

end
end R67.Parcel

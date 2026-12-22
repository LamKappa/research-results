import RP.SF167.MultiDecode
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}


/-- A direct connection in the physical quotient. -/
def Short (P : Prefix g a H) (x y : V) (c : ℚ) : Prop :=
  ∃ F, g.walk (P.material ∪ F) x y ∧ p*g.bill F ≤ c

omit [Fintype V] [DecidableEq V] in
theorem Short.use (hs : Short P x y c) (u : I → ℚ) (S : Finset I) :
    ∃ Q, Advance P Q S x y ∧ Q.claims = P.claims ∧ charge u P Q ≤ c := by
  obtain ⟨F,hx,hp⟩ := hs
  let Q : Prefix g a H := {
    material := P.material ∪ F
    claims := P.claims
    serve := fun i hi j => g.lift_walk (P.serve _ hi j) subset_union_left
    hold := fun i hi => (P.hold _ hi).push (g.walk_self _ _) subset_union_left }
  refine ⟨Q,⟨subset_union_left,Subset.refl _,subset_union_left,hx⟩,rfl,?_⟩
  dsimp only [charge,debit,Q]
  linarith only [hp,mul_le_mul_of_nonneg_left (g.union_le P.material F) p_pos.le]

omit [Fintype V] [DecidableEq V] in
theorem Advance.short (hp : Advance P Q S x y) (he : Q.claims=P.claims)
    (hc : charge u P Q ≤ c) : Short P x y c := by
  refine ⟨Q.material \ P.material,?_,?_⟩
  · rw [union_sdiff_of_subset hp.sub]; exact hp.path
  · unfold charge debit at hc
    rw [he] at hc
    linarith only [hc,congrArg (fun x => p*x) (g.bill_diff hp.sub)]

def potential (P : Prefix g a H) (A : Finset I) : ℕ :=
  groups P + (A \ P.claims).card

theorem Advance.amount (ha : Advance P Q S x y) (hs : S ⊆ A) :
    potential Q A + (Q.claims \ P.claims).card + (groups P - groups Q) = potential P A := by
  have hsub : Q.claims \ P.claims ⊆ A \ P.claims := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hs ((mem_union.mp (ha.only h1)).resolve_left h2),h2⟩
  have he : (A \ P.claims) \ (Q.claims \ P.claims) = A \ Q.claims := by
    ext i
    have h1 : i ∈ P.claims → i ∈ Q.claims := fun h => ha.keep h
    simp only [mem_sdiff]; tauto
  have hcard := card_sdiff_of_subset hsub
  rw [he] at hcard
  have := card_le_card hsub
  have := ha.less
  unfold potential
  omega

theorem Advance.mono (ha : Advance P Q S x y) (hs : S ⊆ A) :
    potential Q A ≤ potential P A := by have := ha.amount hs; omega

/-- A call passing the cheap test does not recurse. Every other call
that delivers its quoted amount has made measurable progress. -/
theorem Advance.strict (ha : Advance P Q S x y) (hs : S ⊆ A)
    (hno : ¬Short P x y (c+k))
    (hc : charge u P Q ≤ c + k*(1 + joinsPaid P Q)) :
    potential Q A < potential P A := by
  by_contra! hn
  have h1 := ha.amount hs
  have h2 := ha.less
  have he : groups P = groups Q := by omega
  have hz : (Q.claims \ P.claims).card = 0 := by omega
  have heq : Q.claims=P.claims := Subset.antisymm (sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp hz)) ha.keep
  apply hno
  apply ha.short heq (u:=u)
  simpa [joinsPaid,he] using hc

theorem Deliver.early (hd : Deliver g a H u S x y c k) (hk : 0 ≤ k)
    (hs : S ⊆ A) (P : Prefix g a H) (hx : Pinned g H P.material x) :
    ∃ Q, Advance P Q S x y ∧ charge u P Q ≤ c + k*(1 + joinsPaid P Q) ∧
        (Short P x y (c+k) ∧ Q.claims=P.claims ∧ charge u P Q ≤ c+k ∨
          ¬Short P x y (c+k) ∧ potential Q A < potential P A) := by
  by_cases h : Short P x y (c+k)
  · obtain ⟨Q,hq,hc,he⟩ := h.use u S
    exact ⟨Q,hq,by linarith only [he,mul_nonneg hk hq.pay_nn],.inl ⟨h,hc,he⟩⟩
  · obtain ⟨Q,hq,he⟩ := hd _ hx
    exact ⟨Q,hq,he,.inr ⟨h,hq.strict hs h he⟩⟩

end
end R67.Parcel

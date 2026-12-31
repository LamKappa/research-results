import RP.SF167.PortDesk
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}
variable [Fintype E] {q : V → V → ℚ}
open Net.Band


/-- All sets of at most n selected eligible names. No large power set
followed by a cardinality filter. -/
def picks (S : Finset I) : ℕ → Finset (Finset I)
  | 0 => {∅}
  | n+1 => insert ∅ (S.biUnion fun i => (picks S n).image (insert i))

theorem in_picks : T ∈ picks S n ↔ T ⊆ S ∧ T.card ≤ n := by
  induction n generalizing T with
  | zero =>
    rw [picks,mem_singleton]
    constructor
    · rintro rfl; simp
    intro h
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2)
  | succ n ih =>
    rw [picks,mem_insert,mem_biUnion]
    constructor
    · rintro (rfl|⟨i,hi,h⟩)
      · simp
      obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := ih.mp hA
      exact ⟨insert_subset hi h1,(card_insert_le _ _).trans (Nat.succ_le_succ h2)⟩
    · rintro ⟨hT,hm⟩
      rcases T.eq_empty_or_nonempty with h|⟨i,hi⟩
      · exact .inl h
      · exact .inr ⟨i,hT hi,mem_image.mpr ⟨T.erase i,ih.mpr
          ⟨(erase_subset _ _).trans hT,by rw [card_erase_of_mem hi]; omega⟩,
          insert_erase hi⟩⟩

theorem picks_bound (S : Finset I) (n : ℕ) : (picks S n).card ≤ (S.card+1)^n := by
  induction n with
  | zero => simp [picks]
  | succ n ih =>
    rw [picks,pow_succ',Nat.add_mul,Nat.one_mul]
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add (card_biUnion_le_card_mul _ _ _ fun _ _ =>
      card_image_le.trans ih) (Nat.one_le_pow _ _ (by omega))

/-- An elementary action has two ports, a visible set of private
coordinates, and the price of at most n quoted legs. -/
abbrev Spec (V I : Type) := V × V × Finset I × ℚ

def admissible (g : Net V E D) (a : I → Pouch D) (b : ℚ) (x y : V)
    (S : Finset I) (r : Finset V × ℚ) :=
  y ∈ r.1 ∧ witnessed g a S r.1 ∧
    (∀ i ∈ S, direct g x (g.ask (a i center)).1 ≤ b ∧ g.walk univ x (g.ask (a i center)).1) ∧
    ∀ i ∈ S, direct g (g.ask (a i center)).1 y ≤ b ∧ g.walk univ (g.ask (a i center)).1 y

instance itemDec (g : Net V E D) (a : I → Pouch D) (b : ℚ) (x y : V)
    (S : Finset I) (r : Finset V × ℚ) : Decidable (admissible g a b x y S r) := by
  unfold admissible witnessed
  infer_instance

def pieces (g : Net V E D) (a : I → Pouch D) (S : Finset I) (q : V → V → ℚ)
    (h b : ℚ) (w n : ℕ) : Finset (Spec V I) :=
  ((univ : Finset V) ×ˢ univ ×ˢ picks S w).biUnion fun R =>
    ((plans g univ (jointPrice g q h) n {R.1}).filter
      (admissible g a b R.1 R.2.1 R.2.2)).image
        (fun l => (R.1,R.2.1,R.2.2,l.2))

variable {r : ℕ}

theorem pieces_bound (g : Net V E D) (a : I → Pouch D) (S : Finset I) (q : V → V → ℚ)
    (h b : ℚ) (r n : ℕ) :
    (pieces g a S q h b r n).card ≤
      Fintype.card V * (Fintype.card V * (S.card+1)^r) *
        (Fintype.card V * Fintype.card V + 1)^n := by
  unfold pieces
  apply le_trans (card_biUnion_le_card_mul _ _
    ((Fintype.card V * Fintype.card V + 1)^n) ?_)
  · rw [card_product,card_product,card_univ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (picks_bound _ _)))
  · intro l _
    exact card_image_le.trans ((card_filter_le _ _).trans (plans_bound _ _ _ _ _))

theorem in_pieces :
    (x,y,T,c) ∈ pieces g a S q h b r n ↔
    T ⊆ S ∧ T.card ≤ r ∧ ∃ X, (X,c) ∈ plans g univ (jointPrice g q h) n {x} ∧
      admissible g a b x y T (X,c) := by
  constructor
  · intro ht
    obtain ⟨⟨v,w,B⟩,he,hp⟩ := mem_biUnion.mp ht
    obtain ⟨⟨X,s⟩,hX,hc⟩ := mem_image.mp hp
    change (v,w,B,s) = (x,y,T,c) at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc
    obtain ⟨h1,h2⟩ := in_picks.mp (mem_product.mp (mem_product.mp he).2).2
    exact ⟨h1,h2,X,mem_filter.mp hX⟩
  · rintro ⟨hs,hc,X,h1,h2⟩
    exact mem_biUnion.mpr ⟨(x,y,T),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_univ _,in_picks.mpr ⟨hs,hc⟩⟩⟩,mem_image.mpr ⟨(X,c),mem_filter.mpr ⟨h1,h2⟩,rfl⟩⟩

end
end R67.Parcel

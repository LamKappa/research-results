import RP.SF167.BandSkeleton
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


variable [Fintype V]

def plans (g : Net V E D) (N : Finset E) (q : V → V → ℚ) :
    ℕ → Finset V → Finset (Finset V × ℚ)
  | 0,X => {(X,0)}
  | n+1,X =>
    insert (X,0) (univ.biUnion fun a : V × V =>
      if a.1 ∈ X ∧ g.walk N a.1 a.2 then
        (plans g N q n (insert a.2 X)).image fun k => (k.1,q a.1 a.2+k.2)
      else ∅)

theorem plans_spec : (S,c) ∈ plans g N q n X ↔ ∃ m ≤ n, Mesh g N q X S m c := by
  induction n generalizing S c X with
  | zero =>
    constructor
    · intro h
      have he : S = X ∧ c = 0 := by simpa [plans] using h
      rw [he.1,he.2]; exact ⟨0,le_rfl,.stop⟩
    · rintro ⟨m,hm,h⟩
      obtain rfl := Nat.eq_zero_of_le_zero hm
      cases h
      simp [plans]
  | succ n ih =>
    rw [plans,mem_insert,mem_biUnion]
    constructor
    · rintro (h|⟨⟨a,b⟩,_,h⟩)
      · obtain ⟨h1,h2⟩ := Prod.mk.inj h
        rw [h1,h2]; exact ⟨0,Nat.zero_le _,.stop⟩
      · dsimp only at h
        split at h
        next hh =>
          obtain ⟨⟨S',u⟩,ht,he⟩ := mem_image.mp h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          obtain ⟨m,hm,ha⟩ := ih.mp ht
          exact ⟨m+1,Nat.succ_le_succ hm,.arc hh.1 hh.2 ha⟩
        next => simp at h
    · rintro ⟨m,hm,h⟩
      cases h with
      | stop => exact Or.inl rfl
      | @arc X R x y k t hx hxy hk =>
        right
        refine ⟨(x,y),mem_univ _,?_⟩
        dsimp only
        rw [ite_eq_left (And.intro hx hxy)]
        exact mem_image.mpr ⟨(S,t),ih.mpr ⟨k,Nat.le_of_succ_le_succ hm,hk⟩,rfl⟩

theorem plans_bound (g : Net V E D) (N : Finset E) (q : V → V → ℚ)
    (X : Finset V) (n : ℕ) :
    (plans g N q n X).card ≤ (Fintype.card V * Fintype.card V + 1)^n := by
  induction n generalizing X with
  | zero => simp [plans]
  | succ n ih =>
    rw [plans]
    apply (card_insert_le _ _).trans
    have h := Nat.pow_le_pow_left
      (show 1 ≤ Fintype.card V * Fintype.card V + 1 by omega) n
    rw [one_pow] at h
    rw [pow_succ',Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add _ h
    conv_rhs => lhs; rw [← Fintype.card_prod,← card_univ]
    apply card_biUnion_le_card_mul
    intro a _
    split
    · exact card_image_le.trans (ih _)
    · simp

def planPrices (g : Net V E D) (N : Finset E) (q : V → V → ℚ) (p : V → ℚ)
    (H : Finset V) (x y : V) (n : ℕ) :=
  ((plans g N q n {x}).filter (fun a => y ∈ a.1)).image fun a => net p (a.1 ∩ H) a.2

theorem planPrices_le (hp : ∀ v, 0 ≤ p v) (hr : R ⊆ H)
    (h : Wire g N q x (insert y R) n c) :
    ∃ a ∈ planPrices g N q p H x y n, a ≤ net p R c := by
  obtain ⟨B,hb,k,hk,z,hz,hm⟩ := h
  have hsub : R ⊆ B ∩ H := subset_inter ((subset_insert _ _).trans hb) hr
  refine ⟨net p (B ∩ H) z,mem_image.mpr ⟨(B,z),
    mem_filter.mpr ⟨plans_spec.mpr ⟨_,hk,hm⟩,hb (mem_insert_self _ _)⟩,rfl⟩,?_⟩
  unfold net Δ
  linarith only [hz,value_mono hp hsub]

end Band
end
end R67.Net

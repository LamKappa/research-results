import RP.SF85.DeskClose
namespace R85.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}


abbrev Plan (V : Type) := (Finset V × ℚ) × List (V × V)

def prefixArc (m : V → V → ℚ) (d : V × V) (r : Plan V) : Plan V :=
  ((r.1.1,m d.1 d.2 + r.1.2),d::r.2)

def scripts (g : Net V E D) (N : Finset E) (m : V → V → ℚ) :
    ℕ → Finset V → Finset (Plan V)
  | 0,X => {((X,0),[])}
  | n+1,X =>
    insert ((X,0),[]) (univ.biUnion fun a : V × V =>
      if a.1 ∈ X ∧ can g N a.1 a.2 then
        (scripts g N m n (insert a.2 X)).image (prefixArc m a)
      else ∅)

omit [DecidableEq E] in
theorem scripts_bound (g : Net V E D) (N : Finset E) (m₀ : V → V → ℚ)
    (X : Finset V) (n : ℕ) :
    (scripts g N m₀ n X).card ≤ (Fintype.card V * Fintype.card V + 1)^n := by
  induction n generalizing X with
  | zero => simp [scripts]
  | succ n ih =>
    rw [scripts]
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

theorem backptr (hc : (S,c) ∈ plans g N m₀ n X) :
    ∃ j, ((S,c),j) ∈ scripts g N m₀ n X := by
  induction n generalizing X c with
  | zero =>
    simp only [plans,mem_singleton] at hc
    rw [hc]
    exact ⟨[],by simp [scripts]⟩
  | succ n ih =>
    rw [plans,mem_insert,mem_biUnion] at hc
    rcases hc with h|⟨a,_,h⟩
    · rw [h];exact ⟨[],mem_insert_self _ _⟩
    split at h
    next he =>
      obtain ⟨⟨T,r⟩,hh,hs⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
      obtain ⟨j,hj⟩ := ih hh
      refine ⟨a::j,mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,?_⟩)⟩
      rw [ite_eq_left (And.intro he.1 ((can_test _ _ _ _).mpr he.2))]
      exact mem_image.mpr ⟨_,hj,rfl⟩
    next => simp at h

theorem follow [QCode V] [QCode E] (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b) (hf : Backed t₀ f₀)
    (hs : ((S,c),w₀) ∈ scripts g N (t₀.arc b) n X)
    (hh : Valid g N p L x X a h) :
    X ⊆ S ∧ Valid g N p L x S (a+c) (weave g p f₀ X h w₀) := by
  induction n generalizing X a c h w₀ with
  | zero =>
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := by simpa [scripts] using hs
    rw [add_zero];exact ⟨Subset.refl _,hh⟩
  | succ n ih =>
    rw [scripts,mem_insert,mem_biUnion] at hs
    rcases hs with h'|⟨⟨u,v⟩,_,h'⟩
    · obtain ⟨he,rfl⟩ := Prod.mk.inj h'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [add_zero];exact ⟨Subset.refl _,hh⟩
    split at h'
    next he =>
      obtain ⟨⟨⟨T,r⟩,l⟩,hj,hj'⟩ := mem_image.mp h'
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := by simpa [prefixArc] using hj'
      have hc := append_arc hp hb hh he.1 (hf u v ((can_test _ _ _ _).mp he.2))
      obtain ⟨h1,h2⟩ := ih hj hc
      exact ⟨(subset_insert _ _).trans h1,h2.weaken (Subset.refl _) (Subset.refl _)
        (add_assoc _ _ _).le⟩
    next => simp at h'
end Desk
end
end R85.Net.Band


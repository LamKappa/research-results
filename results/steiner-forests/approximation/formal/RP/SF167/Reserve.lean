import RP.SF167.Rebate
/-! Keep an entire sum space in reserve during the weighted step. The row
space downstairs is quotiented by the *single* edge rows only. -/
namespace R67
noncomputable section
open Finset Module Submodule

variable {M N I U R : Type} [AddCommGroup M] [Module Bit M] [AddCommGroup N] [Module Bit N]
    [FiniteDimensional Bit M] [FiniteDimensional Bit N]

def faithful (L : M →ₗ[Bit] N) (G : Submodule Bit M) : Prop :=
  ∀ x ∈ G, L x = 0 → x = 0
variable {L : M →ₗ[Bit] N} {G H X : Submodule Bit M}

omit [FiniteDimensional Bit M] [FiniteDimensional Bit N] in
theorem faithful.sub (h : faithful L H) (h0 : G ≤ H) : faithful L G :=
  fun x hx => h x (h0 hx)

omit [FiniteDimensional Bit M] [FiniteDimensional Bit N] in
theorem escrow_ok (L : M →ₗ[Bit] N) (G X : Submodule Bit M) :
    G ≤ (((X ⊔ G).map L).mkQ.comp L).ker := by
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨x,(show G ≤ X ⊔ G from le_sup_right) hx,rfl⟩

def escrow (L : M →ₗ[Bit] N) (G X : Submodule Bit M) :
    (M ⧸ G) →ₗ[Bit] N ⧸ (X ⊔ G).map L :=
  G.liftQ (((X ⊔ G).map L).mkQ.comp L) (escrow_ok L G X)

omit [FiniteDimensional Bit M] [FiniteDimensional Bit N] in
theorem escrow_apply (x : M) :
    escrow L G X (G.mkQ x) = ((X ⊔ G).map L).mkQ (L x) := rfl

omit [FiniteDimensional Bit M] [FiniteDimensional Bit N] in
theorem escrow_map :
    (H.map G.mkQ).map (escrow L G X) = (H.map L).map ((X ⊔ G).map L).mkQ := by
  rw [← Submodule.map_comp,← Submodule.map_comp]
  rfl

/-- The direct-sum hypothesis is supplied by choosing distinct private
demand coordinates on the reserved sums and cutting conflicting receipts. -/
theorem escrow_faithful {v : U → M} {T : Finset U}
    (h : faithful L (rows v T ⊔ (H ⊔ G))) (bind : Indep (H ⊔ G) v T) :
    faithful (escrow L G (rows v T)) (H.map G.mkQ) := by
  apply dim_injective
  apply le_antisymm (finrank_map_le _ _)
  let B := rows v T
  have ha := dim_quot ((B ⊔ G).map L) (H.map L)
  rw [← Submodule.map_sup, sup_left_comm] at ha
  have he : dim ((B ⊔ (H ⊔ G)).map L) = dim (H ⊔ G) + T.card :=
    (dim_transport h).trans bind
  have hl : dim ((B ⊔ G).map L) ≤ dim G + T.card :=
    (finrank_map_le L _).trans (dim_rows_sup _ _ _)
  have hb := dim_quot G H
  rw [escrow_map]
  unfold B at *
  unfold dim at *
  omega

set_option maxHeartbeats 1000000 in
theorem before_sides {v : U → M} {T : Finset U}
    (h : faithful L (rows v T ⊔ (H ⊔ G))) (bind : Indep (H ⊔ G) v T)
    {w : I → M} {B : Finset I}
    (kept : Indep ⊥ (escrow L G (rows v T) ∘ (G.mkQ ∘ w)) B) :
    faithful L (rows w B ⊔ G) ∧ Indep ((rows w B ⊔ G).map L) (L ∘ v) T := by
  let P := rows v T ⊔ G
  have h0 : faithful L P := h.sub (by unfold P; exact sup_le_sup le_rfl le_sup_right)
  have h1 : Indep (P.map L) (L ∘ w) B := by
    have h2 := dim_quot (P.map L) ((rows w B).map L)
    rw [map_rows,map_rows] at h2
    have hk : dim (rows (((P.map L).mkQ) ∘ (L ∘ w)) B) = B.card := by
      unfold Indep at kept
      rw [sup_bot_eq,show dim (⊥ : Submodule Bit (N ⧸ P.map L)) = 0 by simp [dim],zero_add] at kept
      exact kept
    unfold Indep
    omega
  have h2 : faithful L (rows w B ⊔ P) := embed_extend h0 h1
  have h3 : faithful L (rows w B ⊔ G) := h2.sub (sup_le_sup le_rfl (show G ≤ P from le_sup_right))
  refine ⟨h3,?_⟩
  have hx : dim (rows v T ⊔ (H ⊔ G)) = dim (H ⊔ G) + T.card := bind
  have h4 : dim P = dim G + T.card := by
    have h5 := dim_rows_sup G v T
    have h6 := finrank_sup_add_finrank_inf_eq P (H ⊔ G)
    have h7 := dim_mono (show G ≤ P ⊓ (H ⊔ G) from le_inf le_sup_right le_sup_right)
    have h8 : P ⊔ (H ⊔ G) = rows v T ⊔ (H ⊔ G) := by
      unfold P
      rw [sup_assoc,sup_eq_right.mpr (show G ≤ H ⊔ G from le_sup_right)]
    rw [h8] at h6
    unfold P at *
    unfold dim at *
    omega
  have h5 := dim_rows_sup G w B
  have h6 := dim_rows_sup (rows w B ⊔ G) v T
  have h7 := dim_transport h0
  have h8 := dim_transport h2
  unfold Indep at h1 ⊢
  rw [← map_rows,← Submodule.map_sup] at h1 ⊢
  rw [dim_transport h3, show rows v T ⊔ (rows w B ⊔ G) = rows w B ⊔ P by
    unfold P; rw [sup_left_comm]]
  rw [h8,h7,h4] at h1
  rw [sup_left_comm] at h6
  unfold P at *
  omega

end
end R67

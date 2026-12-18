import RP.SF85.GreedyRank
/-! §8.2. Protect the whole projected space of requested row sums.
Choose a physical side for each sum only after all other classes have been
selected. The inductive replacement avoids choosing determinants. -/
namespace R85
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {M N I : Type} [AddCommGroup M] [Module Bit M] [AddCommGroup N] [Module Bit N]
variable [FiniteDimensional Bit M] [FiniteDimensional Bit N]

omit [FiniteDimensional Bit N] in
theorem dim_injective {L : M →ₗ[Bit] N} {U : Submodule Bit M}
    (h : dim (U.map L) = dim U) : ∀ x ∈ U, L x = 0 → x = 0 := by
  have eq := (L.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,range_subtype] at eq
  have hk : (L.comp U.subtype).ker = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    unfold dim at h
    omega
  intro x hx hz
  have h0 : (⟨x,hx⟩ : U) ∈ (L.comp U.subtype).ker := hz
  rw [hk,Submodule.mem_bot] at h0
  exact congrArg (fun z : U => z.val) h0

omit [FiniteDimensional Bit N] in
theorem embed_extend {L : M →ₗ[Bit] N} {U : Submodule Bit M}
    {v : I → M} {S : Finset I}
    (h : ∀ x ∈ U, L x = 0 → x = 0)
    (hi : Indep (U.map L) (L ∘ v) S) :
    ∀ x ∈ rows v S ⊔ U, L x = 0 → x = 0 := by
  apply dim_injective
  apply le_antisymm (finrank_map_le _ _)
  rw [Submodule.map_sup,map_rows]
  unfold Indep at hi
  change dim (rows v S ⊔ U) ≤ dim (rows (L ∘ v) S ⊔ U.map L)
  rw [hi,dim_transport h]
  exact dim_rows_sup _ _ _

omit [FiniteDimensional Bit M] [FiniteDimensional Bit N] in
theorem rows_agree {v u : I → M} {S : Finset I} (h : ∀ i ∈ S, v i = u i) :
    rows v S = rows u S := by
  apply le_antisymm
  · exact rows_le.mpr fun i hi => h i hi ▸ row_mem _ hi
  · exact rows_le.mpr fun i hi => (h i hi).symm ▸ row_mem _ hi

omit [FiniteDimensional Bit N] in
theorem extra_row {v : I → M} {i : I} {S : Finset I} [DecidableEq I]
    {U : Submodule Bit M} (hi : i ∉ S) (h : Indep U v (insert i S)) :
    Indep U v S ∧ v i ∉ rows v S ⊔ U := by
  unfold Indep at h ⊢
  rw [rows_insert,sup_assoc,card_insert_of_notMem hi] at h
  have h0 := dim_rows_sup U v S
  have h1 := dim_sup_le (one (v i)) (rows v S ⊔ U)
  have h2 := dim_one_le (v i)
  refine ⟨by omega,?_⟩
  intro hn
  rw [sup_eq_right.mpr (one_le.mpr hn)] at h
  omega

omit [FiniteDimensional Bit N] in
theorem pick_side {l r : I → M} (S : Finset I) (U : Submodule Bit M)
    (h : Indep U (fun i => l i + r i) S) :
    ∃ b : I → Bool, Indep U (fun i => if b i then l i else r i) S := by
  induction S using Finset.induction_on generalizing U with
  | empty => exact ⟨fun _ => false,by simp [Indep]⟩
  | @insert i S hi ih =>
    obtain ⟨hs,hx⟩ := extra_row hi h
    let V := rows (fun i => l i + r i) S ⊔ U
    obtain ⟨z,hz⟩ : ∃ z : Bool, (if z then l i else r i) ∉ V := by
      by_cases ha : l i ∈ V
      · exact ⟨false,fun hb => hx (V.add_mem ha hb)⟩
      · exact ⟨true,ha⟩
    let x := if z then l i else r i
    have hxu : x ∉ U := fun hu => hz ((show U ≤ V from le_sup_right) hu)
    have ht : Indep (one x ⊔ U) (fun i => l i+r i) S := by
      unfold Indep at hs ⊢
      rw [sup_left_comm,dim_inc (show x ∉ V from hz),dim_inc hxu]
      unfold V
      omega
    obtain ⟨b,hb⟩ := ih (one x ⊔ U) ht
    let b' := fun j => if j=i then z else b j
    refine ⟨b',?_⟩
    have he : (if b' i then l i else r i) = x := by simp [b',x]
    have heq : rows (fun j => if b' j then l j else r j) S =
        rows (fun j => if b j then l j else r j) S := by
      apply rows_agree
      intro j hj
      have hj' : j ≠ i := fun e => hi (e ▸ hj)
      simp [b',hj']
    unfold Indep at hb ⊢
    rw [rows_insert,he,heq,sup_assoc,sup_left_comm,hb,dim_inc hxu,card_insert_of_notMem hi]
    omega

end
end R85

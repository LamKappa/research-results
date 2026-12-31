import RP.SF167.TierPay
import RP.SF167.Combined

namespace R67.Tier
noncomputable section
open Finset Module Submodule Contacts
open scoped Classical
variable {I K R M N O : Type} [DecidableEq I] [DecidableEq K]
    [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]
    {v : I → M} {col : I → K} {A Z : Finset I} {D T B : Finset R} {lo hi : R → I}
    {w : I → ℚ} {m y : R → ℚ} [LinearOrder O] {ord : I → O}


namespace Schedule
variable (h : Schedule D lo hi Z w y m)
include h
theorem weighted (hF : Across v col A Z D lo hi ord)
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (L : M →ₗ[Bit] N)
    (hL : ∀ x ∈ rows (pairSum v lo hi) D, L x = 0 → x = 0) :
    ∃ B ⊆ A, Indep ⊥ (L ∘ v) B ∧
      (∑ j ∈ D, m j*y j)/4 ≤ ∑ i ∈ B, w i := by
  obtain ⟨B,hb,hind,_,hspan⟩ := greedy_rank ⊥ (L ∘ v) w A
  refine ⟨B,hb,hind,?_⟩
  have hd (t : ℚ) : ∑ j ∈ above (w ∘ lo) D t, Dues.density lo w m y j ≤
      ∑ _i ∈ above w B t, (4:ℚ) := by
    let T := above (w ∘ lo) D t
    have ht : T ⊆ D := filter_subset _ _
    have hm := h.price_level ht hF
    have hr : rows (L ∘ pairSum v lo hi) T ≤ rows (L ∘ v) (above w A t) := by
      apply rows_le.mpr
      intro j hj
      obtain ⟨hj0,hj1⟩ := mem_above.mp hj
      obtain ⟨ha,hb'⟩ := hF.ends j hj0
      have hl : lo j ∈ above w A t := mem_above.mpr ⟨ha,hj1⟩
      have hh : hi j ∈ above w A t := mem_above.mpr ⟨hb',hj1.trans (h.cheaper j hj0)⟩
      simp only [Function.comp_apply,pairSum,map_add]
      exact Submodule.add_mem _ (row_mem (L ∘ v) hl) (row_mem (L ∘ v) hh)
    have he := hspan t
    simp only [sup_bot_eq] at he
    rw [← map_rows,he] at hr
    have hdim := dim_transport (L:=L) (U:=rows (pairSum v lo hi) T)
      (fun x hx => hL x (rows_mono _ ht hx))
    have h0 : dim (rows (pairSum v lo hi) T) ≤ (above w B t).card :=
      hdim.symm.trans_le ((dim_mono hr).trans (dim_rows_le _ _))
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact hm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h0) (by norm_num))
  have hsum := level_majorization D B (w ∘ lo) (Dues.density lo w m y) w (fun _ => 4)
    (fun j hj => (h.positive _ hj).le) (fun i hi => hw i (hb hi)) hd
  have eq : ∑ j ∈ D, (w ∘ lo) j * Dues.density lo w m y j = ∑ j ∈ D, m j*y j := by
    apply sum_congr rfl
    intro j hj
    exact mul_div_cancel₀ _ (h.positive _ hj).ne'
  rw [eq,← sum_mul] at hsum
  linarith only [hsum]


end Schedule
variable {S₀ : Type}
theorem combine
    (L : M →ₗ[Bit] N) (G : Submodule Bit M)
    (v : I → M) (col : I → K) (A : Finset I) (DuesSet : Finset R)
    (lo hi : R → I) (M₁ : Finset I) (ord : I → O) (w : I → ℚ) (y m : R → ℚ)
    (S : Finset S₀) (l r : S₀ → M)
    (hF : Across (G.mkQ ∘ v) col A M₁ DuesSet lo hi ord)
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (hD : Schedule DuesSet lo hi M₁ w y m)
    (bind : Indep (rows (pairSum v lo hi) DuesSet ⊔ G) (fun i => l i + r i) S)
    (auth : faithful L (rows (fun i => l i+r i) S ⊔ (rows (pairSum v lo hi) DuesSet ⊔ G))) :
    ∃ B ⊆ A, (∑ j ∈ DuesSet, m j*y j)/4 ≤ ∑ i ∈ B, w i ∧
      ∃ b : S₀ → Bool, faithful L
        (rows (fun i => if b i then l i else r i) S ⊔ (rows v B ⊔ G)) ∧
        Indep (rows v B ⊔ G) (fun i => if b i then l i else r i) S := by
  let X := rows (fun i => l i + r i) S
  have hl : ∀ x ∈ rows (pairSum (G.mkQ ∘ v) lo hi) DuesSet, escrow L G X x = 0 → x = 0 := by
    have h0 := escrow_faithful auth bind
    have heq : pairSum (G.mkQ ∘ v) lo hi = G.mkQ ∘ pairSum v lo hi := by
      funext i
      simp [pairSum]
    rw [heq, ← map_rows]
    exact h0
  obtain ⟨B,hb,ind,cost⟩ := hD.weighted hF hw (escrow L G X) hl
  obtain ⟨hf,hx⟩ := before_sides (w:=v) (B:=B) auth bind ind
  have hm : L ∘ (fun i => l i + r i) = fun i => L (l i)+L (r i) := by
    funext i; simp
  rw [hm] at hx
  obtain ⟨b,hb'⟩ := pick_side S _ hx
  let A := rows v B ⊔ G
  let sides := fun i => if b i then l i else r i
  refine ⟨B,hb,cost,b,?_⟩
  have eq : (L ∘ (fun i => if b i then l i else r i)) =
      fun i => if b i then L (l i) else L (r i) := by
    funext i
    simp only [Function.comp_apply]
    split <;> rfl
  have hx' : Indep (A.map L) (L ∘ sides) S := by
    unfold sides
    rw [eq]
    exact hb'
  have ok : faithful L (rows sides S ⊔ A) := embed_extend hf hx'
  refine ⟨ok,?_⟩
  unfold Indep at hx'
  rw [← map_rows, ← Submodule.map_sup,dim_transport ok,dim_transport hf] at hx'
  exact hx'

end
end R67.Tier

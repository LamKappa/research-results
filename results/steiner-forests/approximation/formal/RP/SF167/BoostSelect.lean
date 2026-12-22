import RP.SF167.Boost
import RP.SF167.WideSelect
namespace R67.Wide
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {I O K R M N : Type} [DecidableEq I] [DecidableEq K]
    [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]
    {v : I → M} {col : I → K} {A Z : Finset I} {D T B : Finset R}
    {part : R → Finset I} {lo : R → I}
    {w : I → ℚ} {m y : R → ℚ} [LinearOrder O] {ord : I → O}

variable {S₀ : Type}
theorem boost_combine
    (L : M →ₗ[Bit] N) (G : Submodule Bit M)
    (v : I → M) (col : I → K) (A : Finset I) (DuesSet : Finset R)
    (lo : R → I) (part : R → Finset I) (M₁ : Finset I) (ord : I → O) (w : I → ℚ) (y m : R → ℚ)
    (S : Finset S₀) (l r : S₀ → M)
    (hF : Data (G.mkQ ∘ v) col A M₁ DuesSet part lo ord)
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (hD : Schedule DuesSet part lo M₁ w y m)
    (n : R → ℚ) (ha : ∀ j ∈ DuesSet,n j ≤ bonus (m j))
    (hv : Public (G.mkQ ∘ v) DuesSet part lo)
    (bind : Indep (rows (whole v part) DuesSet ⊔ G) (fun i => l i + r i) S)
    (auth : faithful L (rows (fun i => l i+r i) S ⊔ (rows (whole v part) DuesSet ⊔ G))) :
    ∃ B ⊆ A, (∑ j ∈ DuesSet, n j*y j)/4 ≤ ∑ i ∈ B, w i ∧
      ∃ b : S₀ → Bool, faithful L
        (rows (fun i => if b i then l i else r i) S ⊔ (rows v B ⊔ G)) ∧
        Indep (rows v B ⊔ G) (fun i => if b i then l i else r i) S := by
  let X := rows (fun i => l i + r i) S
  have hl : ∀ x ∈ rows (whole (G.mkQ ∘ v) part) DuesSet, escrow L G X x = 0 → x = 0 := by
    have h0 := escrow_faithful auth bind
    have heq : whole (G.mkQ ∘ v) part = G.mkQ ∘ whole v part := by
      funext i
      simp [whole,map_sum]
    rw [heq, ← map_rows]
    exact h0
  obtain ⟨B,hb,ind,cost⟩ := hD.boost_weighted hF ha hv hw (escrow L G X) hl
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
end R67.Wide

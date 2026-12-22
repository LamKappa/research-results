import RP.SF167.Reserve

/-! Combining the ordered choices of sides with the cut bounds. In particular, two
different masks on the same support may not pool their protected rows. -/
namespace R67
open Finset Module Submodule
noncomputable section

variable {D I T R K M N : Type}
  [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
  [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]

theorem private_keys [DecidableEq T] [Fintype D]
    (G : Submodule Bit (Mask D)) (v : T → Mask D) (S : Finset T)
    (h : ∀ i ∈ S, ∃ d, v i d ≠ 0 ∧ (∀ j ∈ S, j ≠ i → v j d = 0) ∧
      ∀ y ∈ G, y d = 0) :
    Indep G v S := by
  induction S using Finset.induction_on with
  | empty => simp [Indep]
  | @insert i S hi ih =>
    obtain ⟨d,hd,hs,hg⟩ := h i (mem_insert_self _ _)
    have hm : rows v S ≤ (LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) d).ker := by
      apply rows_le.mpr
      intro j hj
      exact hs j (mem_insert_of_mem hj) (fun eq => hi (eq ▸ hj))
    have hn : v i ∉ rows v S ⊔ G := by
      intro h0
      obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h0
      have he' : x d = 0 := LinearMap.mem_ker.mp (hm hx)
      apply hd
      rw [← he,Pi.add_apply,he',hg _ hy,add_zero]
    have ih' : Indep G v S := by
      apply ih
      intro j hj
      obtain ⟨d',h1,h2,h3⟩ := h j (mem_insert_of_mem hj)
      exact ⟨d',h1,fun i hi' => h2 i (mem_insert_of_mem hi'),h3⟩
    unfold Indep at ih' ⊢
    rw [rows_insert,sup_assoc,dim_inc hn,ih',card_insert_of_notMem hi,Nat.add_assoc]

variable [DecidableEq I] [DecidableEq K]
open Contacts

/-- G holds the surviving single edge classes. The pair sums indexed by S
are escrowed. The ordered contacts are the other rebate records. -/
theorem combine_two_modes
    (L : M →ₗ[Bit] N) (G : Submodule Bit M)
    (v : I → M) (col : I → K) (A : Finset I) (DuesSet : Finset R)
    (lo hi : R → I) (M₁ : Finset I) (τ w : I → ℚ) (y m : R → ℚ)
    (S : Finset T) (l r : T → M)
    (hF : Contacts (G.mkQ ∘ v) col A DuesSet lo hi M₁ τ)
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (hD : Dues DuesSet lo hi M₁ w y m)
    (bind : Indep (rows (pairSum v lo hi) DuesSet ⊔ G) (fun i => l i + r i) S)
    (auth : faithful L (rows (fun i => l i+r i) S ⊔ (rows (pairSum v lo hi) DuesSet ⊔ G))) :
    ∃ B ⊆ A, (∑ j ∈ DuesSet, m j*y j)/4 ≤ ∑ i ∈ B, w i ∧
      ∃ b : T → Bool, faithful L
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
  obtain ⟨B,hb,ind,cost⟩ := hD.quarter hF hw (escrow L G X) hl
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
end R67

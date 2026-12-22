import RP.SF167.GreedyRank
/-! Excluding all seven nonzero vectors in a three-dimensional plane,
including after contracting any set of genuine user labels. -/
namespace R67.Binary
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {M E : Type} [AddCommGroup M] [Module Bit M]

def thin (F : Finset E) (v : E → M) :=
  ∀ U : Submodule Bit M, dim U ≤ 3 → ∀ S : Finset M,
    (∀ x ∈ S, x ≠ 0 ∧ x ∈ U ∧ ∃ e ∈ F,v e = x) → S.card ≤ 6

theorem twice (x : M) : x+x=0 := by
  exact (congrArg (· + x) (binary_neg x).symm).trans (neg_add_cancel _)
theorem toggle (x y : M) : x + y + y = x := by rw [add_assoc,twice,add_zero]

variable [FiniteDimensional Bit M] [DecidableEq E]

omit [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M] in
theorem witnesses {v : E → M} {F : Finset E} {S : Finset M}
    (h : ∀ x ∈ S, ∃ e ∈ F,v e=x) :
    ∃ A ⊆ F, Set.InjOn v A ∧ A.image v=S := by
  have hf : ∀ x : ↥S, ∃ e ∈ F, v e = x.val := fun x => h _ x.property
  choose f hf using hf
  let A := univ.image f
  have hs : A ⊆ F := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact (hf x).1
  refine ⟨A,hs,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    rw [(hf _).2,(hf _).2] at he
    exact congrArg f (Subtype.ext he)
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hi
      rw [(hf z).2]
      exact z.property
    intro hx
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨x,hx⟩ : ↥S)),(hf _).2⟩

variable {V D : Type} {g : Net V E D} {P F G : Finset E} {v : E → Mask D}

theorem contracted [Fintype D] (hm : g.Minimal P F) (hr : g.Routing P F v)
    (hg : G ⊆ F) : thin F (Net.shortRow v G) := by
  intro U hu S hs
  obtain ⟨A,ha,hin,he⟩ := witnesses (F:=F) (v:=Net.shortRow v G) (S:=S)
    fun x hx => (hs _ hx).2.2
  have hx (e) (hh : e ∈ A) : Net.shortRow v G e ∈ S := he ▸ mem_image_of_mem _ hh
  have hn : ∀ i ∈ A, Net.shortRow v G i ≠ 0 := fun i hi => (hs _ (hx i hi)).1
  have hd : Disjoint A G := by
    apply disjoint_left.mpr
    intro i hi hj
    apply hn i hi
    change (rows v G).mkQ (v i)=0
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact row_mem _ hj
  have hq : rows (Net.shortRow v G) A ≤ U :=
    rows_le.mpr fun i hi => (hs _ (hx _ hi)).2.1
  have hi := (dim_mono hq).trans hu
  have hc := g.class_bound hm hr ha hg hd hn hin
  rw [← he,card_image_of_injOn hin]
  omega

omit [DecidableEq E] in
theorem no_seven {F : Finset E} {v : E → M} (hv : thin F v)
    (D : Finset M) (hD : D.card=3) (nz : 0 ∉ D) (w : M)
    (φ : M →ₗ[Bit] Bit) (hw : φ w ≠ 0) (hz : ∀ x ∈ D, φ x=0)
    (hr : ∀ x ∈ D, ∃ e ∈ F, v e=x) (hh : ∀ x ∈ insert 0 D, ∃ e ∈ F, v e = x+w)
    (hl : dim (rows id D) ≤ 2) : False := by
  let U := rows id D ⊔ one w
  let S := (insert 0 D).image fun x => x+w
  have hu : dim U ≤ 3 := (dim_sup_le ..).trans (by have := dim_one_le w; omega)
  have hc : S.card = 4 := by
    have hi : Function.Injective (fun x : M => x+w) := fun _ _ h => add_right_cancel h
    unfold S
    rw [card_image_of_injective _ hi,card_insert_of_notMem nz,hD]
  have hx (x) (hi : x ∈ insert (0:M) D) : x ∈ U ∧ φ x=0 := by
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨Submodule.zero_mem _,map_zero _⟩
    exact ⟨(show rows id D ≤ U from le_sup_left) (row_mem id hi),hz _ hi⟩
  have hp (x) (hi : x ∈ S) :
      φ x ≠ 0 ∧ x ∈ U ∧ ∃ e ∈ F, v e=x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact ⟨by rw [map_add,(hx a ha).2,zero_add];exact hw,
      U.add_mem (hx a ha).1 ((show one w ≤ U from le_sup_right) (one_mem w)),hh _ ha⟩
  have hd : Disjoint D S := disjoint_left.mpr fun _ h h' => (hp _ h').1 (hz _ h)
  have he := hv U hu (D ∪ S) (by
    intro x hi
    rcases mem_union.mp hi with h|h
    · exact ⟨fun e => nz (e ▸ h),(hx _ (mem_insert_of_mem h)).1,hr _ h⟩
    exact ⟨fun e => (hp x h).1 (e ▸ map_zero _),(hp x h).2⟩)
  rw [card_union_of_disjoint hd,hc,hD] at he
  omega

end
end R67.Binary

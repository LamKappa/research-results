import RP.SF167.Combined
/-! Account for all copies of an edge class at once. The price is always
a sum over actual IDs belonging to the parent comparator. -/
namespace R67
noncomputable section
open Finset Module Submodule
open scoped Classical

theorem independent_residues {M I : Type} [AddCommGroup M] [Module Bit M]
    [FiniteDimensional Bit M] [DecidableEq I] {U : Submodule Bit M}
    {v : I → M} {A : Finset I} (h : Indep U v A) :
    (∀ i ∈ A, U.mkQ (v i) ≠ 0) ∧ Set.InjOn (U.mkQ ∘ v) A := by
  have hout (i : I) (hi : i ∈ A) : v i ∉ rows v (A.erase i) ⊔ U :=
    (extra_row (notMem_erase i A) (show Indep U v (insert i (A.erase i)) by
      rw [insert_erase hi]; exact h)).2
  constructor
  · intro i hi he
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
    exact hout i hi ((show U ≤ rows v (A.erase i) ⊔ U from le_sup_right) he)
  · intro i hi j hj eq
    simp only [Function.comp_apply,mkQ_apply,Submodule.Quotient.eq] at eq
    by_contra hne
    apply hout i hi
    exact Submodule.mem_sup.mpr ⟨v j,row_mem v (mem_erase.mpr ⟨Ne.symm hne,hj⟩),
      v i-v j,eq,by rw [add_sub_cancel]⟩

namespace Net

variable {V E D I : Type} (g : Net V E D)
def zone (F : Finset E) (s : E → Mask D) (U : Submodule Bit (Mask D)) :=
  F.filter fun e => s e ∈ U

def classIDs (F : Finset E) (s : E → Mask D) (U : Submodule Bit (Mask D))
    (v : Mask D) := F.filter fun e => U.mkQ (s e) = U.mkQ v

theorem zone_in {F : Finset E} {s : E → Mask D} {U : Submodule Bit (Mask D)}
    {e : E} : e ∈ zone F s U ↔ e ∈ F ∧ s e ∈ U := mem_filter

theorem class_in {F : Finset E} {s : E → Mask D} {U : Submodule Bit (Mask D)}
    {v : Mask D} {e : E} : e ∈ classIDs F s U v ↔ e ∈ F ∧ s e - v ∈ U := by
  simp only [classIDs,mem_filter,Submodule.mkQ_apply,Submodule.Quotient.eq]

variable [DecidableEq E] [DecidableEq I]

omit [DecidableEq I] in
theorem redeem (F : Finset E) (s : E → Mask D) (U : Submodule Bit (Mask D))
    (A : Finset I) (v : I → Mask D) (hn : ∀ i ∈ A, U.mkQ (v i) ≠ 0)
    (ht : Set.InjOn (U.mkQ ∘ v) A) :
    g.bill (zone F s U) + (∑ i ∈ A, g.bill (classIDs F s U (v i))) ≤
      g.bill (zone F s (rows v A ⊔ U)) := by
  let f := fun i => classIDs F s U (v i)
  have dis : (↑A : Set I).PairwiseDisjoint f := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e h1 h2
    apply hne
    exact ht hi hj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have sep : Disjoint (zone F s U) (A.biUnion f) := by
    apply Finset.disjoint_left.mpr
    intro e he hu
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hu
    apply hn i hi
    rw [← (mem_filter.mp hi').2,mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact (zone_in.mp he).2
  have sub : zone F s U ∪ A.biUnion f ⊆ zone F s (rows v A ⊔ U) := by
    intro i hi
    rcases mem_union.mp hi with hz|hz
    · obtain ⟨hf,hu⟩ := zone_in.mp hz
      exact zone_in.mpr ⟨hf,(show U ≤ rows v A ⊔ U from le_sup_right) hu⟩
    · obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hz
      obtain ⟨hf,hu⟩ := class_in.mp hj'
      exact zone_in.mpr ⟨hf,Submodule.mem_sup.mpr ⟨_,row_mem _ hj,_,hu,add_sub_cancel _ _⟩⟩
  have h1 := g.bill_mono sub
  rw [g.disjoint_bill sep] at h1
  unfold bill at *
  rw [sum_biUnion dis] at h1
  exact h1

omit [DecidableEq E] [DecidableEq I] in
theorem side_included (F : Finset E) (s : E → Mask D) (U : Submodule Bit (Mask D))
    (v : Mask D) :
    g.bill (F.filter fun e => s e = v) ≤ g.bill (classIDs F s U v) := by
  apply g.bill_mono
  intro i hi
  obtain ⟨hf,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hf,congrArg U.mkQ he⟩


variable [Fintype D] {ι : Type}

def evalRows (m : ι → Mask D) : Mask D →ₗ[Bit] Mask ι where
  toFun x i := pair x (m i)
  map_add' x y := by
    funext i
    simp [pair,add_mul,sum_add_distrib]
  map_smul' a x := by
    funext i
    simp [pair,mul_assoc,mul_sum]

omit [DecidableEq E] [DecidableEq I] in
theorem decode_zone {m : ι → Mask D} (F : Finset E) (s : E → Mask D)
    {U : Submodule Bit (Mask D)} (h : faithful (evalRows m) U) :
    Decodes m s (zone F s U) := by
  intro a ha
  have hm : (∑ e ∈ zone F s U, a e • s e) ∈ U :=
    Submodule.sum_mem _ (fun e he => U.smul_mem _ (zone_in.mp he).2)
  have hz := h _ hm (by
    funext j
    change pair _ _ = 0
    have he : (∑ e ∈ zone F s U, a e • s e) =
        (fun d => ∑ e ∈ zone F s U, a e * s e d) := by
      funext d
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact ha j)
  intro d
  simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hz d

omit [DecidableEq I] in
theorem can_redeem {P F Q : Finset E} {s : E → Mask D} {m : ι → Mask D}
    (hr : g.Routing P F s) (hq : ∀ j, g.realizes P Q (m j))
    {U : Submodule Bit (Mask D)} (h : faithful (evalRows m) U) :
    ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
      g.bill H + g.bill (zone F s U) ≤ g.bill F :=
  g.retire_bill hr (filter_subset _ _) hq (decode_zone F s h)
end Net
end
end R67

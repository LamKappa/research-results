import RP.SF165.Rate.Graph.Count
import RP.SF165.Rate.Graph.Kinds

namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
  [DecidableEq V] [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}
  {Z : Zone G h} {A : Finset E}

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem qr_pos {U : Submodule Bit M} (he : e ∈ A) (hx : v e ∉ U) :
    0 < qr v U A := by
  have hn : (U.mkQ ∘ v) e ∉ (⊥ : Submodule Bit (M ⧸ U)) := by
    simp [hx]
  have ht := dim_inc hn
  rw [sup_bot_eq] at ht
  have h₁ := dim_mono (one_le.mpr (row_mem (U.mkQ ∘ v) he))
  unfold qr
  omega

theorem Zone.quarter (c : Code G v) (ha : A ⊆ Z.inside)
    (hv : ∀ i ∈ A,v i ∉ whole v h) :
    A.card ≤ 4*qr v (Z.far v) A := by
  rcases A.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,card_empty]; omega
  have h₀ := qr_pos hi (show v i ∉ Z.far v from fun h => hv i hi ((Zone.far_iff c (ha hi)).mp h))
  have ht := Zone.local_dim c ha
  have hb := Zone.basic_count c ha
  omega

theorem gather (c : Code G v) (h : E) (w : E → ℕ)
    (hv : ∀ i ∈ A, v i ∉ whole v h)
    (local_bound : ∀ (Z : Zone G h) B, B ⊆ A → B ⊆ Z.inside →
      (∑ i ∈ B,w i) ≤ 4*qr v (Z.far v) B) :
    (∑ i ∈ A,w i) ≤ 4*qr v (whole v h) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|⟨i,hi⟩
    · rw [he,sum_empty];omega
    have hr : i ∉ rim v h := fun hu => hv i hi (row_mem _ hu)
    obtain ⟨D,hd⟩ := Zone.exists_block c hr
    let B := A ∩ D.inside
    let T := A \ B
    have hit : i ∈ B := mem_inter.mpr ⟨hi,hd⟩
    have ht : T ⊂ A := ⟨sdiff_subset,fun hn => (mem_sdiff.mp (hn hi)).2 hit⟩
    have hs := ih T ht (fun j hj => hv _ (ht.1 hj))
      (fun z U hU => local_bound z U (hU.trans ht.1))
    have hm := local_bound D B inter_subset_left inter_subset_right
    have hu : rows v T ⊔ whole v h ≤ D.far v := by
      refine sup_le (rows_mono _ ?_) (D.whole_le c)
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => h₂ (mem_inter.mpr ⟨h₁,h⟩)⟩
    have hg := qr_anti v hu B
    have heq : B ∪ T = A := union_sdiff_of_subset inter_subset_left
    have hdis : Disjoint B T := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
    have hh := qr_split v (whole v h) B T
    rw [heq] at hh
    rw [← heq,sum_union hdis]
    rw [heq]
    omega

theorem four_ports (c : Code G v) (h : E)
    (hv : ∀ i ∈ A, v i ∉ whole v h) :
    A.card ≤ 4*qr v (whole v h) A := by
  have hh := gather c h (fun _ => 1) hv
    (fun D B hb hd => by
      rw [sum_const,smul_eq_mul,mul_one]
      exact Zone.quarter c hd (fun i hi => hv _ (hb hi)))
  simpa using hh

end
end R65.Rate.Graph

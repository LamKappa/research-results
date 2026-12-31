import RP.SF165.Ledger.PriorBlock

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} 

namespace Sizes
variable {H : Finset (Finset V)} {A : Finset (Era V E)}


theorem separate (g : Net V E D) (P F : Finset E) (r q : Era V E) (J : Finset V) :
    (traffic g P F q J : Set (Finset V)).PairwiseDisjoint (before g P F r J) := by
  intro U hU W hW hne
  apply disjoint_left.mpr
  intro B hu hw
  obtain ⟨x,hx⟩ := g.nonempty_part (parent_part (mem_filter.mp (mem_filter.mp hu).1).1)
  have h₁ := (g.eq_of_in_part (parent_part (mem_filter.mp hU).1) x).mp ((mem_filter.mp hu).2 hx)
  have h₂ := (g.eq_of_in_part (parent_part (mem_filter.mp hW).1) x).mp ((mem_filter.mp hw).2 hx)
  exact hne (h₁.trans h₂.symm)

theorem newly (ho : r.old ⊆ q.old) :
    (labels g P F J q \ labels g P F J r).card + count g P F q J ≤ count g P F r J := by
  let A := (traffic g P F q J).filter fun W => key g P F J W ∉ labels g P F J r
  have hs : labels g P F J q \ labels g P F J r ⊆ A.image (key g P F J) := by
    intro i hi
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hi
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨W,mem_filter.mpr ⟨hw,hn⟩,rfl⟩
  have hu : (traffic g P F q J).biUnion (before g P F r J) ⊆ traffic g P F r J := by
    intro U hU
    obtain ⟨W,_,hw⟩ := mem_biUnion.mp hU
    exact (mem_filter.mp hw).1
  have hh : A.card+(traffic g P F q J).card ≤
      ((traffic g P F q J).biUnion (before g P F r J)).card := by
    rw [card_biUnion (separate g P F r q J)]
    have ht : A.card = ∑ W ∈ traffic g P F q J, if key g P F J W ∉ labels g P F J r then 1 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    rw [ht,show (traffic g P F q J).card = ∑ _ ∈ traffic g P F q J,(1:ℕ) by simp,
      ← sum_add_distrib]
    apply sum_le_sum
    intro W hw
    split
    next he =>
      exact Nat.lt_of_not_ge fun h => he (inherited ho hw h)
    next => simpa using card_pos.mpr (prior ho hw)
  exact le_trans (Nat.add_le_add_right ((card_le_card hs).trans card_image_le) _)
    (hh.trans (card_le_card hu))

def library (g : Net V E D) (P F : Finset E) (J : Finset V) (A : Finset (Era V E)) :=
  A.biUnion (labels g P F J)

theorem book_size (hc : ActualClock g P F h Y T) (J : Finset V) (hs : A ⊆ T)
    (hr : r ∈ A) (hl : ∀ q ∈ A,r.finish ≤ q.finish) :
    (library g P F J A).card ≤ (labels g P F J r).card + count g P F r J := by
  induction A using Finset.strongInductionOn generalizing r with
  | _ A ih =>
    let A' := A.erase r
    have he : library g P F J A = labels g P F J r ∪ library g P F J A' := by
      unfold library A'
      conv_lhs => rw [← insert_erase hr,biUnion_insert]
    rw [he]
    rcases A'.eq_empty_or_nonempty with h₀|h₀
    · simp [library,h₀]
    obtain ⟨q,hq,hmin⟩ := exists_min_image A' Era.finish h₀
    have hs' : A' ⊆ T := (erase_subset ..).trans hs
    have hi := ih A' (erase_ssubset hr) hs' hq hmin
    have hn := newly (g:=g) (P:=P) (F:=F) (J:=J)
      (hc.nested (hs hr) (hs' hq) (hl _ (mem_erase.mp hq).2)).1
    have hL : labels g P F J q ⊆ library g P F J A' :=
      fun _ hu => mem_biUnion.mpr ⟨q,hq,hu⟩
    have hI := card_le_card (inter_subset_inter hL
      (Subset.refl (labels g P F J r)))
    have h₁ := card_union_add_card_inter (labels g P F J r) (library g P F J A')
    have h₃ := card_sdiff_add_card_inter (labels g P F J q) (labels g P F J r)
    rw [inter_comm (library g P F J A')] at hI
    omega

end Sizes
end
end R65.Ledger

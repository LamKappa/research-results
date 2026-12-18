import RP.SF85.OnePerKey
namespace R85.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ} {n : ℕ}
namespace Calc

def nextPrice (A : Finset V) (D : Finset I) (p : V → ℚ) (w : I → ℚ) (r : V) :=
  (insert (p r) (A.image p ∪ D.image w)).min' (insert_nonempty _ _)

theorem clock [QCode I] (h : Sturdy s E M A p w r) (hr : r ∈ A) :
    Discount s E M A p w r (edgeKeys s E A) (nextPrice A (edgeKeys s E A) p w r) := by
  let D := edgeKeys s E A
  let t := nextPrice A D p w r
  have hd := traces s E A
  have ht : t ∈ insert (p r) (A.image p ∪ D.image w) := min'_mem _ _
  have hb : (∃ v ∈ A, p v=t) ∨ (∃ i ∈ D, w i=t) := by
    rcases mem_insert.mp ht with he|he
    · exact .inl ⟨r,hr,he.symm⟩
    exact (mem_union.mp he).imp mem_image.mp mem_image.mp
  refine ⟨h,hr,hd,?_,fun v hv => min'_le _ _
    (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hv))),
    fun i hi => min'_le _ _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi))),hb⟩
  rcases hb with ⟨x,hx,e⟩|⟨i,hi,e⟩
  · exact (h.prizes _ hx).1.trans_eq e
  exact (h.positive _ (hd.sub hi)).trans_eq e

theorem pay_back [QCode V] (h : Discount s E M A p w r D t) {X : Finset V}
    (a : Prices s (live E (cutPrice w t D)) (M ∩ live E (cutPrice w t D))
      (live A (dropAll p t)) (dropAll p t) (cutPrice w t D) r X d) :
    let Y := winners s E A X
    Prices s E M A p w r Y (award Y t d) := by
  let Y := winners s E A X
  have hx := a.winners.trans (live_sub _ _)
  obtain ⟨hy,hxy,ha,hr⟩ := winners_ok hx (a.distinct.more (live_sub _ _))
  change Represents s E A Y at hr
  have hzero (v) (hv : v ∉ Y) : award Y t d v = 0 := by
    simp [award,hv,a.absent v (fun he => hv (hxy he))]
  refine ⟨hy,ha,?_,?_,hzero,?_,fun _ hs hn => h.charge a ha hy hs hn⟩
  · intro v hv
    have he : d v ≤ dropAll p t v := by
      by_cases hp : v ∈ live A (dropAll p t)
      · exact a.bound v hp
      · rw [a.absent v (fun h => hp (a.winners h))]
        exact h.pe' v hv
    unfold dropAll at he
    unfold award
    split <;> linarith only [he,h.time]
  · intro v
    unfold award
    split <;> linarith only [a.pos v,h.time]
  · have hc := h.traces.count h.compatible h.hr h.rooted
      (fun i hi => h.toSturdy.nontrivial hi) h.marked h.toSturdy.witness hr
    have hypos := hr _ h.hr
    have hy0 : 0 < Y.card := card_pos.mpr (by obtain ⟨x,h',_⟩ := hypos; exact ⟨x,h'⟩)
    have hc' : (D.card:ℚ)+M.card+2 ≤ 2*(Y.card:ℚ) := by
      exact_mod_cast (show D.card+M.card+2 ≤ 2*Y.card by omega)
    have hd (T : Finset V) (hs : X ⊆ T) : (∑ v ∈ T, d v) = ∑ v ∈ X, d v :=
      (sum_subset hs (fun v _ hv => a.absent v hv)).symm
    rw [h.bills.1,h.bills.2,← sum_subset hy (fun v _ => hzero v),sum_award (Subset.refl _),hd _ hxy]
    have hh := a.total
    rw [hd _ a.winners,dropAll] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hc' h.time.le]


end Calc
end
end R85.Split


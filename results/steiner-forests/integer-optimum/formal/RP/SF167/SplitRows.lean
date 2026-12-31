import RP.SF167.TwoSides
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}


variable (hc : ActualClock g P F h Y T)
    (hr : r ∈ T) (hp : privateTime g P F r J)
include hc hr hp

theorem summed_good (A : Finset (Finset V))
    (ha : A ⊆ goodSites g P F T r J) (ht : g.target P F d ≠ J) :
    (∑ U ∈ A,word g U) d = 0 := by
  rw [sum_apply]
  apply sum_eq_zero
  intro U hu
  by_contra he
  exact ht (private_name (oneAt hc hr hp (mem_filter.mp (ha hu)).1) he)

theorem all_good_sum : (∑ U ∈ goodSites g P F T r J, word g U) = 0 := by
  let G := goodSites g P F T r J
  funext d
  by_cases hd : g.target P F d=J
  · by_cases he : ∃ U ∈ G,word g U d ≠ 0
    · obtain ⟨U,hU,hv⟩ := he
      have h₁ := good_pair hv hU hd
      have ht : G ⊆ g.active r.old := fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).1
      have hx := h₁ (mem_insert_self ..)
      have hy := h₁ (mem_insert_of_mem (mem_singleton_self _))
      change (∑ U ∈ G,word g U) d = 0
      rw [name_sum G ht d]
      simp [Net.sig,siteBit,G,hx,hy]
    push Not at he
    rw [sum_apply]
    exact sum_eq_zero he
  exact summed_good hc hr hp _ (Subset.refl _) hd

theorem final_side (_hq : q ∈ T) (hle : r.old ⊆ q.old)
    (hu : W ∈ g.active q.old) (hw : word g W=finalMask g P F T J) :
    (∑ U ∈ goodSites g P F T r J with U ⊆ W, word g U) = finalMask g P F T J := by
  let G := goodSites g P F T r J
  let A := G.filter fun U => U ⊆ W
  have ha : A ⊆ g.active r.old := fun _ hu => (mem_filter.mp (mem_filter.mp
    (mem_filter.mp hu).1).1).1
  funext d
  change (∑ U ∈ A, word g U) d = _
  by_cases hd : g.target P F d=J
  · by_cases he : ∃ U ∈ G,word g U d ≠ 0
    · obtain ⟨U,hU,hv⟩ := he
      have h₁ := good_pair hv hU hd
      have ht (v) (hv : g.block r.old v ∈ G) :
          siteBit g r A v = Net.tag W v := by
        simp only [siteBit,Net.tag,A,mem_filter,hv,true_and,name_meets (parent_part hu) hle]
      have hx := ht _ (h₁ (mem_insert_self ..))
      have hy := ht _ (h₁ (mem_insert_of_mem (mem_singleton_self _)))
      rw [name_sum A ha,←hw,word,Net.sig,Net.sig,hx,hy]
    push Not at he
    rw [sum_apply,sum_eq_zero (fun U (hu : U ∈ A) => he U (mem_filter.mp hu).1)]
    by_contra hn
    have h₁ : finalMask g P F T J d ≠ 0 := Ne.symm hn
    have hv : waits g q d := ((on_row hu).mp (hw.symm ▸ h₁ : word g W d ≠ 0)).1
    have ht := prior_wait hle hv
    have hs := (at_site ht (mem_insert_self ..)).2
    have hb : g.block r.old (g.ask d).1 ∈ G := by
      refine mem_filter.mpr ⟨owner_row.mpr ⟨d,hd,ht,mem_insert_self ..⟩,?_⟩
      intro h
      exact h₁ (h.2 _ hs)
    exact hs (he _ hb)
  rw [summed_good hc hr hp A (filter_subset ..) hd]
  exact (not_ne_iff.mp fun h => hd (last_iff.mp h).1).symm

theorem balanced (hn : 2 < count g P F r J) (hL : lastAlone g P F T J) :
    ∃ A B : Finset (Finset V), Disjoint A B ∧ A ∪ B = goodSites g P F T r J ∧
      (∑ U ∈ A,word g U) = finalMask g P F T J ∧
      (∑ U ∈ B,word g U) = finalMask g P F T J := by
  obtain ⟨q,hq,hp',he⟩ := hL
  obtain ⟨W,hw⟩ := card_pos.mp (private_iff.mp hp').1
  have heq := terminal hc hq hw (oneAt hc hq hp' hw) he
  have hq' : r.finish ≤ q.finish := by
    by_contra! ht
    exact hn.not_ge ((count_mono (hc.nested hq hr ht.le).1).trans_eq he)
  let G := goodSites g P F T r J
  let A := G.filter fun U => U ⊆ W
  let B := G \ A
  have hdis : Disjoint A B := disjoint_sdiff_self_right
  have hf : A ∪ B = G := union_sdiff_of_subset (filter_subset ..)
  have hm : ∑ U ∈ A,word g U=finalMask g P F T J :=
    final_side hc hr hp hq (hc.nested hr hq hq').1 (mem_filter.mp hw).1 heq
  refine ⟨A,B,hdis,hf,hm,?_⟩
  have h₀ := all_good_sum hc hr hp
  change (∑ U ∈ G,word g U) = 0 at h₀
  rw [←hf,sum_union hdis,hm] at h₀
  exact (add_left_cancel (h₀.trans (Binary.twice _).symm))

end
end R67.Era

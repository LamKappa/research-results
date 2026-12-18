import RP.SF85.VarCohort
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era.Season
variable [tune : Precision]
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


include hc

theorem zone_size (s : ℚ) (l : Shift) (J : Finset V) :
    (zone g P F T s l J).card ≤ limit := by
  let S := snapshots g P F T s l J
  rcases S.eq_empty_or_nonempty with he|hn
  · unfold zone
    rw [show snapshots g P F T s l J = ∅ from he]
    simpa using (show 1 ≤ limit by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ base_pos.ne'))
  obtain ⟨r,hr,hmax⟩ := exists_max_image _ finish hn
  obtain ⟨hr',hJ,hs⟩ := mem_filter.mp hr
  refine le_trans (card_le_card ?_) hs
  apply insert_subset (cohort_self hJ r l)
  intro K hK
  obtain ⟨q,hq,he⟩ := mem_biUnion.mp hK
  exact cohort_later (hc.nested (mem_filter.mp hq).1 hr' (hmax q hq)).2 he

theorem zones_nested (h : J' ∈ cohort g P F T s l r J)
    (hr : r ∈ snapshots g P F T s l J) : zone g P F T s l J' ⊆ zone g P F T s l J := by
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hr
  have hs := small_cohort h2 h1 h3
  apply insert_subset (hs h)
  intro K hk
  obtain ⟨q,hq,hK⟩ := mem_biUnion.mp hk
  obtain ⟨hq',_,hq''⟩ := mem_filter.mp hq
  rcases le_total q.finish r.finish with he|he
  · have hq1 := cohort_later (hc.nested hq' h1 he).2 hK
    rw [cohort_same h] at hq1
    exact hs hq1
  · have hh := cohort_same (cohort_later (hc.nested h1 hq' he).2 h)
    rw [hh] at hK hq''
    exact small_cohort h2 hq' hq'' hK

theorem zone_eq (h : J' ∈ zone g P F T s l J) :
    zone g P F T s l J' = zone g P F T s l J := by
  rcases mem_insert.mp h with he|he
  · rw [he]
  obtain ⟨r,hr,h'⟩ := mem_biUnion.mp he
  have hsame := cohort_same h'
  obtain ⟨hr',hJ,hsize⟩ := mem_filter.mp hr
  have hrev : J ∈ cohort g P F T s l r J' := by rw [hsame]; exact cohort_self hJ _ _
  have hsmall : r ∈ snapshots g P F T s l J' :=
    mem_filter.mpr ⟨hr',(in_cohort.mp h').1,by rwa [hsame]⟩
  exact Subset.antisymm (zones_nested hc h' hr) (zones_nested hc hrev hsmall)

theorem zone_from_population (hr : r ∈ T)
    (h1 : J ∈ roster g P F T s l r C) (h2 : J' ∈ roster g P F T s l r C)
    (hs : (roster g P F T s l r C).card ≤ limit) :
    zone g P F T s l J = zone g P F T s l J' := by
  obtain ⟨_,ha,hb,hc'⟩ := mem_filter.mp h2
  have he : cohort g P F T s l r J' = roster g P F T s l r C := by
    unfold cohort roster
    rw [hb,hc']
  exact zone_eq hc (small_cohort ha hr (by rw [he];exact hs) (by rwa [he]))

theorem zone_disjoint {K : Finset V} (h : zone g P F T s l J ≠ zone g P F T s l K) :
    Disjoint (zone g P F T s l J) (zone g P F T s l K) := by
  refine disjoint_left.mpr (fun i hi h1 => ?_)
  exact h ((zone_eq hc hi).symm.trans (zone_eq hc h1))

end Era.Season
end
end R85


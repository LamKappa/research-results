import RP.SF165.Ledger.Occupants
import RP.SF165.Ledger.Payees
import RP.SF167.SplitRows

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

variable {A B : Finset (Finset V)}
variable (hc : ActualClock g P F h Y T) (hr : r ∈ T)
include hc hr

omit [Fintype D] in
theorem group_empty (C : Finset V) :
    (∑ U ∈ localRows g r C,word g U) = 0 := by
  let H := localRows g r C
  funext d
  by_cases hx : ∃ U ∈ H,word g U d ≠ 0
  · obtain ⟨U,hu,hd⟩ := hx
    obtain ⟨hw,rfl,_⟩ := knows (hc.sound _ hr) hu hd
    have hs : positions g r d ⊆ H := own_rows (hc.sound _ hr) hw
    rw [name_sum H (filter_subset ..) d]
    have h₁ := hs (mem_insert_self ..)
    have h₂ := hs (mem_insert_of_mem (mem_singleton_self _))
    change g.sig (siteBit g r H) d = (0:Bit)
    simp [Net.sig,siteBit,h₁,h₂]
  push Not at hx
  rw [sum_apply]
  exact sum_eq_zero hx

theorem group_half (hj : J ∈ presentOwners g P F r C)
    (hq : q ∈ T) (hle : r.finish ≤ q.finish)
    (hw : W ∈ traffic g P F q J) (he : word g W=finalMask g P F T J) :
    (∑ U ∈ localRows g r C with U ⊆ W, word g U) = finalMask g P F T J := by
  let H := localRows g r C
  let A := H.filter fun U => U ⊆ W
  have ha : A ⊆ g.active r.old := (filter_subset ..).trans (filter_subset ..)
  have ho := (hc.nested hr hq hle).1
  have hv := (mem_filter.mp hw).1
  funext d
  change (∑ U ∈ A, word g U) d = _
  by_cases hm : ∃ U ∈ H,word g U d ≠ 0
  · obtain ⟨U,hU,hx⟩ := hm
    obtain ⟨h₁,h₂,_⟩ := knows (hc.sound _ hr) hU hx
    have hp : positions g r d ⊆ H := by
      unfold H
      rw [←h₂]
      exact own_rows (hc.sound _ hr) h₁
    have ht (v) (hv' : g.block r.old v ∈ H) : siteBit g r A v = Net.tag W v := by
      simp only [siteBit,Net.tag,A,mem_filter,hv',true_and,name_meets (parent_part hv) ho]
    have hx := ht _ (hp (mem_insert_self ..))
    have hy := ht _ (hp (mem_insert_of_mem (mem_singleton_self _)))
    rw [name_sum A ha,←he,word,Net.sig,Net.sig,hx,hy]
  push Not at hm
  rw [sum_apply,sum_eq_zero (fun U (hu : U ∈ A) => hm U (mem_filter.mp hu).1)]
  by_contra hn
  have hd : finalMask g P F T J d ≠ 0 := Ne.symm hn
  have hv' : waits g q d := ((on_row hv).mp (he.symm ▸ hd : word g W d ≠ 0)).1
  have hh := prior_wait ho hv'
  have hp : positions g r d ⊆ H :=
    (show positions g r d ⊆ traffic g P F r J from
      (last_iff.mp hd).1 ▸ positions_of_demand hh).trans (rows_in hc hr hj)
  exact (at_site hh (mem_insert_self ..)).2 (hm _ (hp (mem_insert_self ..)))

omit hc in
theorem from_earlier (c : Public.Scene g P F h S m ρ Y T Z)
    (hj : J ∈ presentOwners g P F r C)
    (hn : 2 < Era.count g P F r J) (hJ : Rebate.Hold g P F h T J) :
    ∃ d, g.target P F d=J ∧ Top g ρ r d ∧ finalMask g P F T J d ≠ 0 ∧
      ∃ A B : Finset (Finset V),Disjoint A B ∧ A ∪ B = localRows g r C ∧
        (∑ U ∈ A,word g U)=finalMask g P F T J ∧
        (∑ U ∈ B,word g U)=finalMask g P F T J := by
  obtain ⟨⟨q,hq,hp,he⟩,_⟩ := hJ
  have hq' : r.finish ≤ q.finish := by
    by_contra! ht
    exact hn.not_ge ((count_mono (c.clock.nested hq hr ht.le).1).trans_eq he)
  obtain ⟨W,hw⟩ := card_pos.mp (private_iff.mp hp).1
  have heq := terminal c.clock hq hw (oneAt c.clock hq hp hw) he
  obtain ⟨d,hd,ht⟩ := c.winner hq (as_group c.clock hq
    (mem_filter.mpr ⟨mem_univ J,(private_iff.mp hp).1⟩))
  have h₀ : g.target P F d = J :=
    (private_iff.mp hp).2 _ (occupied_iff.mpr ⟨d,rfl,ht.1⟩)
      ((chamber_group c.clock hq d).trans hd)
  let G := localRows g r C
  let A := G.filter (fun U => U ⊆ W)
  let B := G \ A
  have hd' : finalMask g P F T J d ≠ 0 := by
    rw [←final_eq c.clock hq he]
    exact lead_iff.mpr ⟨h₀,ht.1⟩
  have hf : A ∪ B = G := union_sdiff_of_subset (filter_subset ..)
  have hdis : Disjoint A B := disjoint_sdiff_self_right
  have hm := group_half c.clock hr hj hq hq' hw heq
  refine ⟨d,h₀,c.firstPlace hq hr hq' ht,hd',A,B,hdis,hf,hm,?_⟩
  have hs := group_empty c.clock hr C
  change (∑ U ∈ G,word g U) = 0 at hs
  change (∑ U ∈ A,word g U) = _ at hm
  rw [←hf,sum_union hdis,hm] at hs
  exact add_left_cancel (hs.trans (Binary.twice _).symm)

end
end R65.Ledger

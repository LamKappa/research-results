import RP.SF167.AllRefunds
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

variable {e : D} {b : Occ V E}

def TwiceAt (g : Net V E D) (q : Era V E) (j : Mask D) :=
  (showing g q j).card = 2

theorem both (h₂ : TwiceAt g q j) (hd : j d ≠ 0) :
    waits g q d ∧ showing g q j = positions g q d := by
  have hw : waits g q d := by
    by_contra hn
    unfold TwiceAt at h₂
    rw [vanished g q hd hn,card_empty] at h₂
    contradiction
  exact ⟨hw,eq_of_subset_of_card_le (showing_sub g q hd) ((two_positions hw).trans h₂.symm).le⟩

theorem priority_repeats (hc : ActualClock g P F h Y T)
    (hh : g.Progress P g.cost h) (hi : i ∈ g.labels P h) (h₁ : Pricing.priority g P h i = true) :
    ∃ q ∈ T, TwiceAt g q i := by
  obtain ⟨d,hd,he⟩ := last_paid hh hi
  rw [Pricing.priority,decide_eq_true_eq,he,Net.death,use_name hc hh,during,use_time hc] at h₁
  by_contra! hn
  apply h₁.not_ge
  apply sum_le_sum
  intro q hq
  unfold timeAt
  split
  · apply mul_le_of_le_one_left q.pos.le
    have h₂ : (showing g q i).card ≤ 2 := by
      have ht := at_most g q hd
      unfold events at ht
      exact_mod_cast ht
    have h₃ : (showing g q i).card ≠ 2 := hn q hq
    change ((showing g q i).card:ℚ) ≤ 1
    exact_mod_cast (show (showing g q i).card ≤ 1 by omega)
  next hw => simp [events,vanished g q hd hw]

omit [Fintype D] in
theorem after_pair (hqr : q.old ⊆ r.old)
    (hd : waits g r d) (hj : positions g q d = positions g q e) :
    positions g r d = positions g r e ∧ waits g r e := by
  have hs : positions g r d ⊆ positions g r e := by
    intro W hw
    obtain ⟨U,hu,huw⟩ := has_prior hqr hw
    have ha := (at_site hd hw).1
    obtain ⟨x,hx⟩ := g.nonempty_part (parent_part (at_site (prior_wait hqr hd) hu).1)
    obtain ⟨B,hb,hb'⟩ := lifts_to hqr (hj ▸ hu : U ∈ positions g q e)
    have hbe : B ∈ g.parts r.old := by
      rcases mem_insert.mp hb with he|he
      · exact he.symm ▸ g.mem_parts _ _
      exact (mem_singleton.mp he).symm ▸ g.mem_parts _ _
    have ht := ((g.eq_of_in_part (parent_part ha) x).mp (huw hx)).trans
      ((g.eq_of_in_part hbe x).mp (hb' hx)).symm
    exact ht.symm ▸ hb
  have hw : waits g r e := by
    intro he
    have ht := card_le_card hs
    rw [two_positions hd] at ht
    simp [positions,g.block_eq.mpr he] at ht
  exact ⟨eq_of_subset_of_card_le hs ((two_positions hw).trans (two_positions hd).symm).le,hw⟩

theorem before_pure (hqr : q.old ⊆ r.old)
    (h₂ : TwiceAt g q j) (hd : j d ≠ 0) (hu : U ∈ g.active r.old)
    (hd' : word g U d ≠ 0) : ∀ e, j e ≠ 0 → word g U e ≠ 0 := by
  intro e he
  have hv := (on_row hu).mp hd'
  have hx := after_pair hqr hv.1 ((both h₂ hd).2.symm.trans (both h₂ he).2)
  exact (on_row hu).mpr ⟨hx.2,hx.1 ▸ hv.2⟩

theorem after_pure (hrq : r.old ⊆ q.old)
    (h₂ : TwiceAt g q j) (hd : j d ≠ 0) (hu : U ∈ g.active r.old)
    (hd' : word g U d ≠ 0) (he : word g U e ≠ 0) (he' : waits g q e) :
    j e ≠ 0 := by
  obtain ⟨W,hw,hs⟩ := lifts_to hrq ((on_row hu).mp hd').2
  obtain ⟨S,hS,hS'⟩ := lifts_to hrq ((on_row hu).mp he).2
  obtain ⟨x,hx⟩ := g.nonempty_part (parent_part hu)
  have h₀ := (at_site he' hS)
  have h₁ := (at_site (both h₂ hd).1 hw).1
  have ht := ((g.eq_of_in_part (parent_part h₁) x).mp (hs hx)).trans
    ((g.eq_of_in_part (parent_part h₀.1) x).mp (hS' hx)).symm
  have hh : word g W=j := (mem_filter.mp ((both h₂ hd).2.symm ▸ hw : W ∈ showing g q j)).2
  rw [←hh,ht]
  exact h₀.2

end
end R67.Era

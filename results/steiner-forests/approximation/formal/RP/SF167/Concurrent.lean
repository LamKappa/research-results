import RP.SF167.TimelineGraph
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}


theorem double_row (h : 2 ≤ (showing g r i).card) (hd : i d≠0) :
    waits g r d ∧ positions g r d=showing g r i := by
  have hw : waits g r d := by
    by_contra hn
    rw [vanished g r hd hn,card_empty] at h
    omega
  exact ⟨hw,(eq_of_subset_of_card_le (showing_sub g r hd) ((two_positions hw).trans_le h)).symm⟩

theorem same_sites (h : 2 ≤ (showing g r i).card) (hd : i d≠0) (he : i d'≠0)
    (hs : r.old ⊆ q.old) : positions g q d ⊆ positions g q d' := by
  intro U hu
  obtain ⟨B,hb,hb'⟩ := has_prior hs hu
  have hv := (at_site (double_row h hd).1 hb).1
  obtain ⟨v,hv⟩ := g.nonempty_part (parent_part hv)
  rw [(double_row h hd).2,←(double_row h he).2] at hb
  have ha := into_pair hs hb hv
  have hx : U ∈ g.parts q.old := by
    rcases mem_insert.mp hu with h|h
    · rw [h]; exact g.mem_parts ..
    rw [mem_singleton.mp h];exact g.mem_parts ..
  rwa [show post g q v=U from ((g.eq_of_in_part hx v).mp (hb' hv)).symm] at ha

variable (hc : ActualClock g P F h Y T)
include hc

theorem concurrent (hh : g.Progress P g.cost h) (hi : i ∈ g.labels P h)
    (hx : 1<g.x P h i) : ∃ r ∈ T, 2 ≤ (showing g r i).card := by
  have ht := Net.endpoint_pos hh hi
  rw [Net.x,lt_div_iff₀ ht,one_mul,use_time hc] at hx
  by_contra! hn
  apply hx.not_ge
  apply le_trans _ (time_prefix hc ht.le)
  rw [sum_filter]
  apply sum_le_sum
  intro q hq
  split
  · exact mul_le_of_le_one_left q.pos.le
      (show events g q i ≤ 1 by unfold events; exact_mod_cast
        (show (showing g q i).card ≤ 1 by have := hn q hq;omega))
  next h =>
    have he : showing g q i=∅ := by
      apply eq_empty_of_forall_notMem
      intro U hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      exact h (he ▸ late_bound hc hh hq hu)
    simp [events,he]

theorem still_waits (hr : r ∈ T) (hq : q ∈ T) (hm : 2 ≤ (showing g r i).card)
    (hd : i d≠0) (he : i d'≠0) (hw : waits g q d) : waits g q d' := by
  rcases le_total q.finish r.finish with ht|ht
  · exact prior_wait (hc.nested hq hr ht).1 (double_row hm he).1
  have sub := same_sites hm hd he (hc.nested hr hq ht).1
  have h₁ := (two_positions hw).symm.trans_le (card_le_card sub)
  by_contra hn
  have hb := g.block_eq.mpr (not_not.mp hn)
  simp [positions,hb] at h₁

theorem equal_length (hr : r ∈ T) (hm : 2 ≤ (showing g r i).card)
    (hd : i d≠0) (he : i d'≠0) : during g T d=during g T d' := by
  refine sum_congr rfl ?_
  intro q hq
  have hw : waits g q d ↔ waits g q d' :=
    ⟨still_waits hc hr hq hm hd he,still_waits hc hr hq hm he hd⟩
  rw [timeAt,timeAt,hw]
end Tracks
end Season
end Era
end
end R67

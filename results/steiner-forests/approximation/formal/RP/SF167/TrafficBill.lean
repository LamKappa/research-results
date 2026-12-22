import RP.SF167.Occupied
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}


theorem owner_count (hf : g.Minimal P F) {l : V → Bit} (hp : g.closed P l) :
    (owners g P F (g.sig l)).card ≤ g.width F l := by
  have hsub : owners g P F (g.sig l) ⊆ (g.crossingSet F l).image (g.owner P F) := by
    intro J hJ
    obtain ⟨d,hd,rfl⟩ := owner_iff.mp hJ
    obtain ⟨i,hi,h1⟩ := Net.touched_by hf hp hd
    exact mem_image.mpr ⟨i,hi,h1.symm⟩
  exact (card_le_card hsub).trans card_image_le

theorem incidence_sum (g : Net V E D) (P F : Finset E) (r : Era V E) :
    ∑ J, (count g P F r J:ℚ) =
      ∑ U ∈ g.active r.old, ((owners g P F (word g U)).card:ℚ) := by
  have h1 (J) :
      (count g P F r J:ℚ) =
        ∑ U ∈ g.active r.old, if J ∈ owners g P F (word g U) then (1:ℚ) else 0 := by
    rw [sum_boole]
    rfl
  rw [sum_congr rfl (fun J _ => h1 J),sum_comm]
  apply sum_congr rfl
  intro U _
  simp

include hc

theorem total_load (hf : g.Minimal P F) (hh : g.Progress P g.cost h) :
    ∑ J, load g P F T J ≤ g.bill F := by
  let f := fun z : Stamp V => (g.width F z.cut:ℚ)*z.len
  have hb := Net.pay_budget (g.ledger_funded hh) F
  rw [Net.pay_sum] at hb
  change (∑ i, f ((g.records h P 0).get i)) ≤ _ at hb
  rw [Net.sum_get,hc.account] at hb
  apply le_trans _ hb
  unfold load
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  rw [← sum_mul,incidence_sum,sum_mul]
  apply sum_le_sum
  intro U hu
  have hh' : g.closed P (Net.tag U) :=
    fun i hi => g.active_closed hu _ ((hc.origin _ hr).2.1 hi)
  have he : ((owners g P F (word g U)).card:ℚ) ≤ g.width F (Net.tag U) :=
    by exact_mod_cast owner_count hf hh'
  exact mul_le_mul_of_nonneg_right he r.pos.le

theorem total_ages (hf : g.Minimal P F) (hh : g.Progress P g.cost h) :
    2 * (∑ J, age g P F T J) ≤ g.bill F := by
  rw [mul_sum]
  exact (sum_le_sum (fun _ _ => two_age g P F T _)).trans (total_load hc hf hh)

theorem owner_age (hr : r ∈ T) (hj : 0 < count g P F r J) :
    r.finish ≤ age g P F T J := by
  have h1 := hc.balance _ hr
  rw [zero_add] at h1
  rw [← h1]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hq',ht⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq',hj.trans_le (count_mono (hc.nested hq' hr ht).1)⟩
  exact fun _ _ _ => (Era.pos _).le

omit [Fintype D] in
theorem time_prefix {t : ℚ} (ht : 0 ≤ t) :
    (∑ r ∈ T with r.finish ≤ t, r.len) ≤ t := by
  let Q := T.filter fun r => r.finish ≤ t
  rcases Q.eq_empty_or_nonempty with hq|hn
  · change (∑ r ∈ Q, r.len) ≤ _
    rw [hq,sum_empty]; exact ht
  obtain ⟨r,hr,hmax⟩ := exists_max_image Q finish hn
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  have he := hc.balance _ h1
  rw [zero_add] at he
  refine le_trans ?_ (he.trans_le h2)
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,hmax z hz⟩
  exact fun _ _ _ => (Era.pos _).le

end Era
end
end R67

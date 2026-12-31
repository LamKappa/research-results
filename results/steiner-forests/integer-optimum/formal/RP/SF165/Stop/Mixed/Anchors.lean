import RP.SF165.Stop.Mixed.Collection
import RP.SF165.Stop.Mixed.Types

/-! Demand for the second grouping is a property of an actual
occurrence. A split label receives the explicit per-label supplement. -/

namespace R65.Stop.Mixed
noncomputable section
open Finset R67 R67.Era R67.Era.Season R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (mixed nc splitPart doublePart withinOwners waiting
  stranded realUse θ switchable)
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Crown V}
    {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
    {Q : Partition V}


def mandatory (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (p : Finset V → D) (o : Occ V E) :=
  ∃ J K, owners g P F (letter g o) = {J,K} ∧ J ≠ K ∧
    Rails.needs g P F h T p o.1 J K (letter g o)

def regular (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (s₀ : Mask D → ℚ) (o : Occ V E) :=
  (Cfg.b-largest g P F (activeTime a z) (letter g o))*s₀ (letter g o)

omit tune in
theorem mandate (hc : nc g P F o = 2) (hj : J ∈ owners g P F (letter g o))
    (hJ : ∀ K ∈ owners g P F (letter g o), J ≠ K →
      Rails.needs g P F h T p o.1 J K (letter g o) ∨
      Rails.needs g P F h T p o.1 K J (letter g o)) :
    mandatory g P F h T p o := by
  obtain ⟨K,L,hne,he⟩ := card_eq_two.mp
    (show (owners g P F (letter g o)).card = 2 from hc)
  have ha : ∃ W ∈ owners g P F (letter g o), J ≠ W ∧ owners g P F (letter g o) = {J,W} := by
    rw [he] at hj ⊢
    rcases mem_insert.mp hj with rfl|hh
    · exact ⟨L,by simp,hne,rfl⟩
    rw [mem_singleton.mp hh]
    exact ⟨K,by simp,hne.symm,pair_comm ..⟩
  obtain ⟨W,hw,h₁,h₂⟩ := ha
  exact (hJ W hw h₁).elim (fun h => ⟨J,W,h₂,h₁,h⟩)
    (fun h => ⟨W,J,h₂.trans (pair_comm ..),h₁.symm,h⟩)

omit tune in
theorem forced (hc : nc g P F o = 2)
    (hf : (profile g P F h T o).forced (Pricing.priority g P h (letter g o)) = true) : mandatory g P F h T p o := by
  simp only [Rate.Pair.forced,profile,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hf
  rcases hf with (hf|hf) | ⟨hf,hpr⟩
  · obtain ⟨J,hj⟩ := card_pos.mp (show 0 < (seniorAt g P F h T o).card by omega)
    exact mandate hc (at_high.mp hj).1 fun _ _ _ => .inr (.inr (.inr (at_high.mp hj).2))
  · have he : Brief.smallSites g P F o = owners g P F (letter g o) :=
      eq_of_subset_of_card_le (filter_subset _ _) (hc.trans hf.symm).le
    obtain ⟨J,hj⟩ := card_pos.mp (show 0 < (owners g P F (letter g o)).card from
      (by decide : 0<2).trans_eq hc.symm)
    have ht (K) (hk : K ∈ owners g P F (letter g o)) : count g P F o.1 K=2 :=
      (mem_filter.mp (show K ∈ Brief.smallSites g P F o from he.symm ▸ hk)).2
    exact mandate hc hj fun _ hk _ => .inl (.inr (.inl ⟨ht _ hj,.inl (ht _ hk)⟩))
  obtain ⟨J,hj⟩ := card_pos.mp (show 0 < (Brief.smallSites g P F o).card from
    (by decide : 0<1).trans_eq hf.symm)
  exact mandate hc (mem_filter.mp hj).1 fun _ _ _ =>
    .inl (.inr (.inl ⟨(mem_filter.mp hj).2,.inr hpr⟩))

theorem outage_nn (a : Season.Scene g P F h Y T) {n : ℕ} (plan : Rails.Schedule a p n) (i : Mask D) :
    0 ≤ outage a plan i := by unfold outage; split <;> norm_num

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem ceiling (i : Mask D) : largest g P F (activeTime a z) i ≤ Cfg.o := by
  apply max'_le
  intro u hu
  rcases mem_insert.mp hu with rfl|hh
  · decide +kernel
  obtain ⟨J,_,rfl⟩ := mem_image.mp hh
  exact (R.bounds J).total

theorem anchor_nn (hi : i ∈ g.labels P h) (Q : Partition V) :
    0 ≤ anchor a Q s₀ (activeTime a z) i := by
  have hs := (R.prices _ hi).1
  refine add_nonneg (add_nonneg ?_ ?_) (mul_nonneg (by decide +kernel) ?_)
  · split
    · exact mul_nonneg (sub_nonneg.mpr ((ceiling R i).trans (by decide +kernel))) hs
    exact le_rfl
  · split
    · exact mul_nonneg (by decide +kernel) hs
    exact le_rfl
  unfold reroute
  split
  · exact le_max_left _ _
  exact le_rfl

theorem alternate {n : ℕ} (plan : Rails.Schedule a p n) (ho : o ∈ book g T)
    (hk : a.known (letter g o)) (hm : mandatory g P F h T p o) :
    Cfg.b3*s₀ (letter g o) ≤
      (if (letter g o) ∈ withinOwners a plan.other then Cfg.b3*s₀ (letter g o) else 0) +
        outage a plan (letter g o) := by
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  by_cases he : (letter g o) ∈ plan.split
  · have hs := (R.prices _ hi).2
    have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ Cfg.b3 by decide +kernel)
    rw [outage,ite_eq_left he]
    split
    · linarith only
    linarith only [ht,show Cfg.b3*Cfg.R ≤ 2 by decide +kernel]
  obtain ⟨J,K,he',hn,hh⟩ := hm
  obtain ⟨hr,hu⟩ := at_book.mp ho
  have hv : letter g o ∈ withinOwners a plan.other :=
    mem_filter.mpr ⟨hi,hk,plan.kept hr hu he' hn hk he (.inl hh)⟩
  rw [ite_eq_left hv,outage,ite_eq_right he,add_zero]

end
end R65.Stop.Mixed

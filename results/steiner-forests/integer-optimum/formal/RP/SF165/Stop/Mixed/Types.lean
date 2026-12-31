import RP.SF165.Ledger.Apportion
import RP.SF165.Ledger.Binding
import RP.SF165.Rate.Larger
import RP.SF167.MixedLedger

/-! Actual participant classes. These are defined using the C21
threshold, including on rows with a missing final label. -/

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


def kept (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (o : Occ V E) :=
  (Brief.smallSites g P F o).filter (Rebate.Hold g P F h T)

def seniorAt (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (o : Occ V E) :=
  (owners g P F (letter g o)).filter (senior g P F h T o.1)

def unheld (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (o : Occ V E) :=
  (owners g P F (letter g o)).filter fun J => ¬Rebate.Hold g P F h T J

def profile (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (o : Occ V E) : Rate.Pair :=
  ⟨Brief.m₀ g P F o, (kept g P F h T o).card, (seniorAt g P F h T o).card⟩

def fat (g : Net V E D) (F : Finset E) (o : Occ V E) := decide (weight g F o ≠ 2)

omit tune in
theorem at_low :
    J ∈ kept g P F h T o ↔ J ∈ owners g P F (letter g o) ∧
      count g P F o.1 J = 2 ∧ Rebate.Hold g P F h T J := by
  simp [kept,Brief.smallSites,Brief.sites,Brief.low,and_assoc]

omit tune in
theorem at_high :
    J ∈ seniorAt g P F h T o ↔ J ∈ owners g P F (letter g o) ∧ senior g P F h T o.1 J := mem_filter

omit tune in
theorem at_free :
    J ∈ unheld g P F h T o ↔ J ∈ owners g P F (letter g o) ∧ ¬Rebate.Hold g P F h T J := mem_filter

omit tune in
theorem retained (ho : o ∈ book g T) :
    (owners g P F (letter g o)).filter (Rebate.Hold g P F h T) =
      kept g P F h T o ∪ seniorAt g P F h T o := by
  ext J
  rw [mem_union,at_low,at_high,mem_filter]
  constructor
  · rintro ⟨hj,hh⟩
    rcases (Brief.owner_here ho hj).eq_or_lt with he|he
    · exact .inl ⟨hj,he.symm,hh⟩
    exact .inr ⟨hj,he,hh⟩
  rintro (⟨hJ,_,hs⟩|⟨hJ,_,hs⟩) <;> exact ⟨hJ,hs⟩

omit tune in
theorem disjoint_low_high : Disjoint (kept g P F h T o) (seniorAt g P F h T o) := by
  apply disjoint_left.mpr
  intro J hj hk
  exact (at_high.mp hk).2.1.ne (at_low.mp hj).2.1.symm

omit tune in
theorem counts (ho : o ∈ book g T) :
    (kept g P F h T o).card + (seniorAt g P F h T o).card + (unheld g P F h T o).card = nc g P F o := by
  rw [← card_union_of_disjoint disjoint_low_high,← retained ho]
  exact card_filter_add_card_filter_not ..

omit tune in
theorem sum_cases (ho : o ∈ book g T) (f : Finset V → ℚ) :
    ∑ J ∈ owners g P F (letter g o), f J =
      (∑ J ∈ kept g P F h T o, f J) + (∑ J ∈ seniorAt g P F h T o, f J) +
        ∑ J ∈ unheld g P F h T o, f J := by
  rw [← sum_union disjoint_low_high,← retained ho]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem counts_valid (a : Season.Scene g P F h Y T) (ho : o ∈ book g T)
    (hc : nc g P F o = 2) :
    (profile g P F h T o).Valid ∧ (profile g P F h T o).free = (unheld g P F h T o).card := by
  have hs : seniorAt g P F h T o ⊆ Brief.future g P F h T o := by
    intro J hj
    obtain ⟨hJ,he⟩ := at_high.mp hj
    exact Brief.after_face.mpr ⟨hJ,senior_wait he⟩
  obtain ⟨h₁,_,h₂,h₃,_⟩ := Brief.site_counts a ho
  have hl : (kept g P F h T o).card ≤ Brief.m₀ g P F o := card_filter_le ..
  have hh : (seniorAt g P F h T o).card ≤ Brief.e₀ a o := card_le_card hs
  have ht := counts (P:=P) (F:=F) (h:=h) ho
  simp only [profile,Rate.Pair.Valid,Rate.Pair.free]
  omega

omit tune in
theorem small_card (ho : o ∈ book g T) (hc : nc g P F o = 2) :
    (profile g P F h T o).half = true ↔ (unheld g P F h T o).card = 0 := by
  have h₁ := counts (P:=P) (F:=F) (h:=h) ho
  simp only [Rate.Pair.half,profile,beq_iff_eq]
  omega

end
end R65.Stop.Mixed

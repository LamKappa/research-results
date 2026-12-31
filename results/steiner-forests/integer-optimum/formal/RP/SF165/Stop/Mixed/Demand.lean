import RP.SF165.Stop.Mixed.Reserve

/-! The scalar demand per occurrence is read from the actual
participant set. Its signed allowance is charged at each two-seat
occurrence independently of normality. -/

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


def main (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (o : Occ V E) :=
  if seniorAt g P F h T o = ∅ then
    if heavy g P F o.1 o.2 then Cfg.a else Cfg.φ
  else ∑ J ∈ seniorAt g P F h T o, Rate.spend (adj a z J)

def cost (a : Season.Scene g P F h Y T) (p : Finset V → D) (z : Mask D → Rate.Action)
    (o : Occ V E) :=
  if a.normal o.1 o.2 then main a z o
  else ∑ J ∈ owners g P F (letter g o), tax a p o J

def totalDue (a : Season.Scene g P F h Y T) (p : Finset V → D) (z : Mask D → Rate.Action)
    (o : Occ V E) :=
  cost a p z o + nearDue g P F (adj a z) o

theorem net_identity (ho : o ∈ book g T) :
    nearDue g P F (adj a z) o = ∑ J ∈ kept g P F h T o,adj a z J := by
  rw [nearDue,sum_cases (P:=P) (F:=F) (h:=h) ho]
  have he : (∑ J ∈ seniorAt g P F h T o,closePair g P F o.1 (adj a z) J) = 0 := by
    apply sum_eq_zero
    intro J hj
    exact ite_eq_right (at_high.mp hj).2.1.ne'
  have hf : (∑ J ∈ unheld g P F h T o,closePair g P F o.1 (adj a z) J) = 0 := by
    apply sum_eq_zero
    intro J hj
    simp [closePair,(adjust_off (a:=a) (z:=z) (at_free.mp hj).2).1]
  rw [he,hf,add_zero,add_zero]
  exact sum_congr rfl fun _ hj => ite_eq_left (at_low.mp hj).2.1

theorem senior_card (a : Season.Scene g P F h Y T) (ho : o ∈ book g T) :
    (seniorAt g P F h T o).card ≤ 1 := by
  have hb : seniorAt g P F h T o ⊆ Brief.future g P F h T o := by
    intro J hj
    exact Brief.after_face.mpr ⟨(at_high.mp hj).1,senior_wait (at_high.mp hj).2⟩
  exact (card_le_card hb).trans (Brief.site_counts a ho).2.2.1

theorem senior_eq (ho : o ∈ book g T) (hj : J ∈ seniorAt g P F h T o) :
    main a z o = Rate.spend (adj a z J) := by
  have h₀ := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
    ((senior_card a ho).trans_eq (card_singleton J).symm)).symm
  simp [main,h₀]

omit tune in
theorem two_heavy (hc : nc g P F o = 2) :
    heavy g P F o.1 o.2 ↔ Brief.m₀ g P F o = 2 := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have h₀ : ¬3 ≤ (owners g P F (letter g o)).card := not_le.mpr (hc.trans_lt (by decide))
  change (mixed g P F (letter g o) ∧ (3 ≤ (owners g P F (letter g o)).card ∨
    ∀ J ∈ owners g P F (letter g o), count g P F o.1 J = 2)) ↔ _
  rw [and_iff_right hm,or_iff_right h₀]
  constructor
  · intro h
    have he : Brief.smallSites g P F o = owners g P F (letter g o) := by
      apply Subset.antisymm (filter_subset _ _)
      exact fun _ hj => mem_filter.mpr ⟨hj,h _ hj⟩
    rw [Brief.m₀,he]
    exact hc
  intro he J hJ
  have hx : Brief.smallSites g P F o = owners g P F (letter g o) :=
    eq_of_subset_of_card_le (filter_subset _ _) (hc.trans he.symm).le
  exact (mem_filter.mp (show J ∈ Brief.smallSites g P F o from hx.symm ▸ hJ)).2

theorem main_pair (ho : o ∈ book g T) (hc : nc g P F o = 2) :
    main a z o =
      (profile g P F h T o).promise + (∑ J ∈ seniorAt g P F h T o, Rate.spend (adj a z J)) := by
  unfold main Rate.Pair.promise profile
  simp only [beq_iff_eq,two_heavy hc]
  by_cases he : seniorAt g P F h T o = ∅
  · simp [he]
  have hh : (seniorAt g P F h T o).card = 1 :=
    le_antisymm (senior_card a ho) (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  rw [ite_eq_right he,ite_eq_left hh,zero_add]

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem main_le (ho : o ∈ book g T) : main a z o ≤ Cfg.a := by
  rcases (seniorAt g P F h T o).eq_empty_or_nonempty with he|⟨J,hj⟩
  · rw [main,ite_eq_left he]
    split
    · exact le_rfl
    decide +kernel
  rw [senior_eq ho hj]
  exact (spend_cap R (at_high.mp hj).2.2).trans (by decide +kernel)

end
end R65.Stop.Mixed

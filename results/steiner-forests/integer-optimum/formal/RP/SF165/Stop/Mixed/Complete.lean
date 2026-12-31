import RP.SF165.Stop.Mixed.Regular
import RP.SF165.Stop.Mixed.Odd
import RP.SF165.Stop.Mixed.Three
import RP.SF165.Stop.Mixed.Wide

/-! The mixed-label contract, including irregular tax, regular floors,
and the spend of the unique retained broad participant. -/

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

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R

variable (hp : Rails.Last g P F T p) {n : ℕ} (plan : Rails.Schedule a p n)
include hp

theorem per_occurrence (ho : o ∈ book g T) (hm : mixed g P F (letter g o)) :
    cost a p z o ≤ netDue g P F (adj a z) (output a L s₀ z plan) o := by
  apply le_sub_iff_add_le.mpr
  change totalDue a p z o ≤ output a L s₀ z plan o
  rcases (show 2 ≤ nc g P F o from hm).eq_or_lt with he|he
  · by_cases hk : a.known (letter g o)
    · by_cases hn : a.normal o.1 o.2
      · exact ordinary_pair R plan ho he.symm hn
      exact irregular_pair R plan hp ho he.symm hk hn
    exact unknown R plan ho he.symm hk
  exact many_enough R plan ho he

theorem provide : Multi a key L s₀ z plan.other p (output a L s₀ z plan) := by
  refine ⟨?_,?_,?_,total_budget R plan⟩
  · intro r hr U hu hm hn
    have ho : (⟨r,U⟩ : Occ V E) ∈ book g T := at_book.mpr ⟨hr,hu⟩
    have hh := per_occurrence R hp plan ho hm
    simp only [cost,hn,ite_false] at hh
    exact hh
  · intro r hr U hu hm hn hs
    have ho : (⟨r,U⟩ : Occ V E) ∈ book g T := at_book.mpr ⟨hr,hu⟩
    have he : seniorAt g P F h T ⟨r,U⟩ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro J hj
      exact hs _ (at_high.mp hj).1 (at_high.mp hj).2
    have hh := per_occurrence R hp plan ho hm
    simp only [cost,hn,ite_true,main,he] at hh
    constructor
    · apply le_trans _ hh
      split
      · decide +kernel
      exact le_rfl
    intro h₁
    rw [ite_eq_left h₁] at hh
    exact hh
  intro r hr U hu hm hn J hJ hg
  have ho : (⟨r,U⟩ : Occ V E) ∈ book g T := at_book.mpr ⟨hr,hu⟩
  have hj : J ∈ seniorAt g P F h T ⟨r,U⟩ := at_high.mpr ⟨hJ,hg⟩
  have hh := per_occurrence R hp plan ho hm
  simp only [cost,hn,ite_true,senior_eq ho hj] at hh
  exact hh

theorem complete : ∃ f, Multi a key L s₀ z plan.other p f :=
  ⟨output a L s₀ z plan,provide R hp plan⟩

end
end R65.Stop.Mixed

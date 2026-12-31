import RP.SF165.Stop.Mixed.Types

/-! C10 screened, width-three two-owner case. Uniqueness is needed
within the selected owner's tree. -/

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


theorem one_label (a : Season.Scene g P F h Y T)
    (ho : o ∈ book g T) (hj : J ∈ kept g P F h T o)
    (hw : weight g (tree g P F J) o = 1) :
    ∃ e ∈ g.crossingSet F (Net.tag o.2), a.paths e = finalMask g P F T J := by
  obtain ⟨hr,hu⟩ := at_book.mp ho
  obtain ⟨hJ,h₂,_⟩ := at_low.mp hj
  obtain ⟨e,hs,hb,hx⟩ := Net.onlyOne_iff.mpr hw
  obtain ⟨he,he'⟩ := mem_filter.mp hs
  refine ⟨e,mem_filter.mpr ⟨he,hb⟩,?_⟩
  rw [← two_rows a.clock hr hu hJ h₂,word,←g.routed_sum a.routing (frozen a.clock hr hu),
    map_sum,sum_eq_single e]
  · rw [map_smul,g.isolate_row a.minimal a.routing he,ite_eq_left he',
      (bit_cases _).resolve_left hb,one_smul]
  · intro i hi hn
    rw [map_smul,g.isolate_row a.minimal a.routing hi]
    by_cases heq : g.owner P F i = J
    · rw [hx i (mem_filter.mpr ⟨hi,heq⟩) hn,zero_smul]
    rw [ite_eq_right heq,smul_zero]
  exact fun hn => (hn he).elim

end
end R65.Stop.Mixed

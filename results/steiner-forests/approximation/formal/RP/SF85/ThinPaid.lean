import RP.SF85.PublicSavings
namespace R85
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

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

variable {a} {w' s' : Mask D → ℚ}
  (hw : a.Covers w' s') (hr : r ∈ T) (hu : U ∈ g.active r.old)
include hw hr hu

theorem Covers.shrinkPair (h₀ : a.entries J=∅) (ha : a.roots J={d})
    (hd : word g U d ≠ 0) (ho : owners g P F (word g U)={J}) (hn : g.width F (Net.tag U)=2) :
    p ≤ a.receipts w' r U := by
  apply sum_window hw hr hu (J:=J)
  intro I _
  apply guarantees hw hr hu
  apply le_add_of_le_of_nonneg _ (a.claim_bound hr hu _ _).1
  have he : a.goods J I=support F a.paths {d} := by
    simp [goods,wordsAt,Pouch.collected,ha,h₀]
  have hbad : ¬g.crossingSet F (Net.tag U) ⊆ a.goods J I := by
    intro hsub
    rw [he] at hsub
    have ht (e : E) (he : e ∈ g.crossingSet F (Net.tag U)) : a.paths e d≠0 := by
      obtain ⟨_,d',hd',hh⟩ := mem_filter.mp (hsub he)
      rw [mem_singleton.mp hd'] at hh
      exact hh
    have h1 : g.width F (Net.tag U) ≤ 1 := card_le_one.mpr fun i hi j hj =>
      a.once_only hr hu hd hn.le hi hj (ht _ hi) (ht _ hj)
    omega
  obtain ⟨e,he',hx⟩ := not_subset.mp hbad
  exact a.used_or_missing (mem_filter.mpr
    ⟨a.primary_share hr hu ho hn.le he',(mem_filter.mp he').2⟩) hx

theorem Covers.shrinkSingle (h₀ : a.entries J=∅) (ha : a.roots J={d})
    (hd : word g U d=0) (ho : owners g P F (word g U)={J}) (hn : g.width F (Net.tag U)=1) :
    p ≤ a.receipts w' r U := by
  have hj : J ∈ owners g P F (word g U) := by simp [ho]
  apply hw.quiet hr hu (a.tree_one hr hu hj (by rw [hn,ho,card_singleton]))
  · intro d' hd'
    rw [ha,mem_singleton] at hd'
    rwa [hd']
  simp [h₀]
end Docket
end Era
end
end R85

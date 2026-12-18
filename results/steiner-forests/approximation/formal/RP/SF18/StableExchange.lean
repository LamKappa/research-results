import RP.SF18.TreeMerge
/-! A strengthened form of §4. The deletion is fixed before the material C
is known. All physical IDs in the intersection are credited exactly once. -/
namespace RSF.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}


theorem withdraw (hf : g.Stable F p) (h : g.Prices F M p d) (S : Finset V) :
    ∃ T ⊆ F, ∀ C, g.joins C S →
      g.score (F \ T ∪ C) p + ((∑ v ∈ S, d v) - peak d S) +
        g.bill ((F \ T) ∩ C) ≤ g.score F p + g.bill C := by
  obtain ⟨T,ht,ha⟩ := g.authorize h S
  refine ⟨T,ht,?_⟩
  intro C hc
  have he := g.merge_rent hf h ht ha hc
  unfold score
  linarith only [he,g.bill_diff ht,g.bill_union (F \ T) C]

/-- Equations (13) and (14) with the retained edge overlap and stability
of the returned subforest, including S = ∅. -/
theorem stable_exchange (hf : g.Stable F p) (hm : M ⊆ F) (hw : g.Marked M p) :
    ∃ d : V → ℚ, (∀ v, 0 ≤ d v ∧ d v ≤ p v) ∧
      g.rent F p + g.bill M + g.bill (F \ M)/2 ≤ ∑ v, d v ∧
      ∀ S, ∃ T ⊆ F, ∀ C, g.joins C S →
        ∃ H ⊆ (F \ T) ∪ C, g.Stable H p ∧
          g.score H p + ((∑ v ∈ S, d v) - peak d S) + g.bill ((F \ T) ∩ C)
            ≤ g.score F p + g.bill C := by
  obtain ⟨d,h⟩ := g.forest_prices hf hm hw
  refine ⟨d,g.prices_bound h,?_,?_⟩
  · linarith only [g.prices_total h,g.bill_diff hm]
  · intro S
    obtain ⟨T,ht,he⟩ := g.withdraw hf h S
    refine ⟨T,ht,?_⟩
    intro C hc
    obtain ⟨H,hH,hS,hmin⟩ := g.stabilize hf.nn (F \ T ∪ C)
    exact ⟨H,hH,hS,by linarith only [hmin _ (Subset.refl _),he _ hc]⟩

end
end RSF.Net

import DD.Core
import DD.Scale.Prune
/-! A fully specified order of bounded groups. For an arbitrary feasible
real vector this is a mathematical statement. The separate algorithm
theorem only operates on binary-encoded graph inputs. -/
namespace DD
open KSum Physical Clock Finset
noncomputable section
variable {V E I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {G : Network V E} {r : V} {U : List V} {body : I → Finset V}
    {c : E → ℝ} {k : ℕ} {F : I → Finset E} {idx : List I} {x : I → ℝ}

theorem fixed_vector (h : Valid idx.toFinset body x U.toFinset k) (hc : ∀ i, 0 ≤ c i)
    (col : ∀ i ∈ idx.toFinset, spans G (F i) (insert r (body i)))
    {pay : I → Finset V → Finset E}
    (best : ∀ i ∈ idx.toFinset, ∀ A ⊆ body i, BestBuy G r c (body i) A (pay i A))
    (es : List E) (all : ∀ i, i ∈ es) :
    let l := Clock.run idx body x (charge c pay) U.toFinset.card U.toFinset
    let P := Scale.polish G es (r::U) (bought pay l)
    Clock.Order idx.toFinset body U.toFinset l ∧ l.length ≤ U.toFinset.card ∧
      P ⊆ bought pay l ∧ Tree G (insert r U.toFinset) P ∧
      bill c P ≤ beta * ∑ i ∈ idx.toFinset, x i * bill c (F i) := by
  intro l P
  have z : ∀ i ∈ idx.toFinset, charge c pay i ∅ = 0 :=
    fun _ hi => charge_empty hc (best _ hi _ (empty_subset _))
  have order : Clock.Order idx.toFinset body U.toFinset l :=
    (Clock.run_spec idx h.toCover z _ (Subset.refl _) (le_refl _)).1
  obtain ⟨s,q,le⟩ := apply_prices treeComparison h hc col best (le_refl _)
  have ready : spans G (bought pay l) (r::U).toFinset := by rw [List.toFinset_cons];exact s
  obtain ⟨small,t⟩ := Scale.polished all ready
  rw [List.toFinset_cons] at t
  exact ⟨order,le,small,t,(Scale.price_mono hc small).trans q⟩
end
end DD

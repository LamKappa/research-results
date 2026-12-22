import RP.SF167.VisibleCash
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

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

theorem limited (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hf : a.frames J I H) (ht : a.pertains c J r U) (hx : e₁ ∈ a.labelEdges J U)
    (hne : e₁ ∉ a.inner J I) :
    g.width H (Net.tag U) ≤ 1 := by
  have hs : g.crossingSet H (Net.tag U) ⊆ (g.crossingSet F (Net.tag U)).erase e₁ := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    have h₁ : e ∈ a.inner J I := (mem_union.mp (hf.2.1 he)).resolve_left
      (fun hp => hj (sub_eq_zero.mpr (a.locked hr hu e hp)))
    exact mem_erase.mpr ⟨fun h => hne (h ▸ h₁),
      mem_filter.mpr ⟨tree_sub (mem_filter.mp h₁).1,hj⟩⟩
  have h0 := card_le_card hs
  rw [card_erase_of_mem (a.label_sub J U hx)] at h0
  exact h0.trans (Nat.sub_le_sub_right ht.2.2.1 1)

omit [DecidableEq D] in
theorem short_walk (hf : a.frames J I H) (hs : g.width H (Net.tag U)≤1)
    (hx : x ∈ U) (hy : y ∈ U) (hw : g.walk (P ∪ a.inner J I) x y)
    (he : ∀ v ∈ U, a.purse J I H v < radius*g.publicTime P h i) :
    (prepaid g P).within x y (radius*g.publicTime P h i) := by
  have hw' := hf.2.2 _ _ hw
  obtain ⟨v,hv,h1⟩ := (prepaid g P).pay_large hf.1 hs hw' hx hy
  exact ⟨g.path H x y,g.path_walk hf.1 hw',h1.trans ((a.actual_floor J I H v).trans
    (he _ hv).le)⟩

end Docket
end Era
end
end R67

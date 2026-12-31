import RP.SF167.Reentry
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



theorem pocket (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hf : a.frames J I H) (ht : a.pertains c J r U)
    (hi : word g U ∈ I) (hx : x ∈ U) (hx' : a.admitsSide (word g U) x)
    (he₁ : e₁ ∈ a.labelEdges J U) (hne : e₁ ∉ a.inner J I)
    (hm : ∀ v ∈ U,a.purse J I H v < radius*g.publicTime P h (word g U)) :
    ∃ e ∈ g.crossingSet (a.road (word g U)) (Net.tag U), e ∈ a.inner J I ∧
    e ∈ g.crossingSet F (Net.tag (a.sector J I U x)) ∧
    ∀ y ∈ U, (prepaid g P).within x y ((radius+2*Sweep.reach)*g.publicTime P h (word g U)) →
      ∀ f ∈ tree g P F J, g.jump (Net.tag (a.sector J I U y)) f ≠ 0 →
        f=e ∧ y ∈ a.sector J I U x := by
  have hs := a.limited hr hu hf ht he₁ hne
  have h₀ := a.closed_sector hr hu x J I
  have hh := a.side_still ht.1 hx' (show a.sector J I U x ⊆ U from inter_subset_left)
    (a.inside_sector hx J I)
  obtain ⟨e,he⟩ := card_pos.mp (a.also_crosses h₀ _ hh)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  have hx₀ : (prepaid g P).within x x ((radius+2*Sweep.reach)*g.publicTime P h (word g U)) :=
    ((prepaid g P).within_self _).mono (mul_nonneg
      (add_nonneg radius_pos.le (by positivity)) (g.public_nn ..))
  obtain ⟨he,he',hx₂⟩ := a.sees hf hs hm hx' hi hx hx₀ (a.roads ht.1 h₁) h₂
  refine ⟨e,mem_filter.mpr ⟨h₁,he'⟩,he,mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩,?_⟩
  intro y hy hxy f hf' hf₀
  obtain ⟨h₃,h₄,h₅⟩ := a.sees hf hs hm hx' hi hy hxy hf' hf₀
  have hle : ((g.crossingSet F (Net.tag U)).erase e₁).card ≤ 1 := by
    rw [card_erase_of_mem (a.label_sub _ _ he₁)]
    exact Nat.sub_le_sub_right ht.2.2.1 1
  have heq : f=e := card_le_one.mp hle _
    (mem_erase.mpr ⟨fun h => hne (h ▸ h₃),mem_filter.mpr ⟨tree_sub hf',h₄⟩⟩) _
    (mem_erase.mpr ⟨fun h => hne (h ▸ he),mem_filter.mpr ⟨(mem_filter.mp h₁).1,he'⟩⟩)
  subst f
  refine ⟨rfl,mem_inter.mpr ⟨hy,?_⟩⟩
  exact g.in_block.mpr (g.walk_trans (g.walk_symm (g.in_block.mp h₅)) (g.in_block.mp hx₂))

omit [DecidableEq D] in
theorem recorded_side {d : D} (hE : e ∈ F) (hd : g.target P F d=J)
    (hs : g.closed P (Net.tag S)) (he : ∀ f ∈ tree g P F J, g.jump (Net.tag S) f ≠ 0 → f=e) :
    word g S d ≠ 0 ↔ e ∈ g.crossingSet F (Net.tag S) ∧ a.paths e d ≠ 0 := by
  have zero (f) (hf : f ∈ F) (hne : f ≠ e) :
      g.jump (Net.tag S) f * a.paths f d = 0 := by
    by_cases hn : a.paths f d = 0
    · rw [hn,mul_zero]
    have hJ := (g.owned a.minimal a.routing hf hn).symm.trans hd
    have ht := not_not.mp (mt (he f (mem_filter.mpr ⟨hf,hJ⟩)) hne)
    rw [ht,zero_mul]
  rw [word,a.routing _ hs,sum_eq_single_of_mem e hE zero]
  simp [Net.crossingSet,hE]
end Docket
end Era
end
end R67

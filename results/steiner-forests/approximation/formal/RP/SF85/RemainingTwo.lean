import RP.SF85.AnchorPrice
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

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)
variable (hs : v.selected J)
include hs


open Tracks

omit hs in
omit tune [DecidableEq D] [Fintype E] in
theorem rest_equiv (h₂ : 2 ≤ (showing g r i).card) (h₄ : count g P F r J ≤ 4)
    (ho : owners g P F i={J}) (hd : g.target P F d=J) (hw : waits g r d)
    (hn : i d=0) : traffic g P F r J \ showing g r i = positions g r d := by
  have hc : showing g r i ⊆ traffic g P F r J := by
    intro U hu
    obtain ⟨hu,hx⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu,by rw [hx,ho];simp⟩
  have ht : positions g r d ⊆ traffic g P F r J := hd ▸ positions_of_demand (P:=P) (F:=F) hw
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro U hu
    refine mem_sdiff.mpr ⟨ht hu,?_⟩
    intro hh
    exact (at_site hw hu).2 ((mem_filter.mp hh).2 ▸ hn)
  rw [two_positions hw,card_sdiff_of_subset hc]
  unfold count at h₄
  omega

omit hs in
include a in
omit [DecidableEq D] [Fintype E] in
theorem complement_rows (hr : r ∈ T) (hm : soloNow g P F r J)
    (h₂ : 2 ≤ (showing g r i).card) (h₄ : count g P F r J ≤ 4)
    (ho : owners g P F i={J}) (hu : U ∈ traffic g P F r J \ showing g r i) :
    traffic g P F r J \ showing g r i ⊆ showing g r (word g U) := by
  have h₁ (X) (hx : X ∈ traffic g P F r J \ showing g r i)
      (d : D) (hd : word g X d ≠ 0) :
      traffic g P F r J \ showing g r i = positions g r d := by
    obtain ⟨hx,h'⟩ := mem_sdiff.mp hx
    have hw := (on_row (mem_filter.mp hx).1).mp hd
    have hz : i d=0 := by
      by_contra hn
      exact h' ((double_row h₂ hn).2 ▸ hw.2)
    exact rest_equiv h₂ h₄ ho (a.solo_target hr hx hm hd) hw.1 hz
  intro X hx
  refine mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1,?_⟩
  funext d
  have he : word g X d≠0 ↔ word g U d≠0 := by
    constructor
    · intro hd
      exact (at_site ((on_row (mem_filter.mp (mem_sdiff.mp hx).1).1).mp hd).1
        ((h₁ X hx _ hd) ▸ hu)).2
    intro hd
    exact (at_site ((on_row (mem_filter.mp (mem_sdiff.mp hu).1).1).mp hd).1
        ((h₁ U hu _ hd) ▸ hx)).2
  rcases bit_cases (word g X d) with h|h
  · exact h.trans (not_not.mp (mt he.mpr (not_not.mpr h))).symm
  exact h.trans ((bit_cases _).resolve_left (he.mp (ne_zero_of_eq_one h))).symm

theorem repeated_last (hr : r ∈ T) (hm : soloNow g P F r J)
    (hJ : J ∈ working g P F r) (h₄ : count g P F r J ≤ 4)
    (h₂ : 2 ≤ (showing g r i).card) (hp : 1 < g.x P h i)
    (ho : owners g P F i={J}) (hn : i≠finalMask g P F T J) :
    2 ≤ occurrences g P F r J (finalMask g P F T J) := by
  let d₀ := v.anchor J
  let S := traffic g P F r J \ showing g r i
  let L := finalMask g P F T J
  obtain ⟨U,hu⟩ := card_pos.mp (lt_of_lt_of_le (show 0<2 by decide) h₂)
  obtain ⟨hu,hx⟩ := mem_filter.mp hu
  have hi : i ∈ g.labels P h := hx ▸ appears_public a.clock hr hu
  have h₀ (d) (hd : L d ≠ 0) : S=positions g r d ∧ waits g r d := by
    obtain ⟨he,ht⟩ := last_iff.mp hd
    have hw := (wait_test a.clock hr).mpr
      ((owner_age a.clock hr (working_iff.mp hJ)).trans_eq ht.symm)
    have hy : i d=0 := by
      by_contra h
      exact hn (Net.exclusive a.history hi (a.visible (a.root_final hs.2.1)) hp
        (v.premium hs).1 h hd)
    exact ⟨rest_equiv h₂ h₄ ho he hw hy,hw⟩
  have hd : L d₀≠0 := (v.anchor_true hs).2
  have hS : S.card=2 := by rw [(h₀ d₀ hd).1,two_positions (h₀ d₀ hd).2]
  refine hS.symm.trans_le (card_le_card ?_)
  intro W hw
  have hc := complement_rows (a:=a) hr hm h₂ h₄ ho hw
  have he (d) (hd : L d≠0) : word g W d≠0 :=
    (at_site (h₀ d hd).2 ((h₀ d hd).1 ▸ hw)).2
  have ht : 2 ≤ (showing g r (word g W)).card := hS.symm.trans_le (card_le_card hc)
  refine mem_filter.mpr ⟨(mem_sdiff.mp hw).1,?_⟩
  funext d
  have heq : word g W d≠0 ↔ L d≠0 := by
    refine ⟨fun h => ?_,he d⟩
    exact last_iff.mpr ⟨a.solo_target hr (mem_sdiff.mp hw).1 hm h,
      (equal_length a.clock hr ht h (he d₀ hd)).trans (last_iff.mp hd).2⟩
  rcases bit_cases (word g W d) with h|h
  · exact h.trans (not_not.mp (mt heq.mpr (not_not.mpr h))).symm
  exact h.trans ((bit_cases _).resolve_left (heq.mp (ne_zero_of_eq_one h))).symm

end Board
end Scene
end Season
end Era
end
end R85

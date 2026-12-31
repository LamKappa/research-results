import RP.SF167.GuardPairs

/-! Two coordinate tests settle all missed ones of a hypothetical label.
Coordinates where the label has a zero require the second edge too. -/
namespace R65.Test
open R67 R67.Guard Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {u l : E × E} {e j : E} {a b d : D} {x y : Mask D} {J : Finset V}
    {R S : Finset D}
    (hm : g.Minimal P F) (hr : g.Routing P F v)

def covers (x z : Mask D) : Prop := ∀ d,x d ≠ 0 → z d ≠ 0
def line (F : Finset E) (v : E → Mask D) (a : D) := F.filter fun e => v e a ≠ 0

include hm hr in
theorem between {t : E} (he : e ∈ line F v a) (hj : j ∈ line F v a)
    (ht : t ∈ line F v a)
    (hl : (branch g P F a e).card ≤ (branch g P F a j).card)
    (hu : (branch g P F a j).card ≤ (branch g P F a t).card)
    (h₁ : v e d ≠ 0) (h₂ : v t d ≠ 0) : v j d ≠ 0 := by
  obtain ⟨h₃,h₄⟩ := mem_filter.mp he
  obtain ⟨h₅,h₆⟩ := mem_filter.mp hj
  obtain ⟨h₇,h₈⟩ := mem_filter.mp ht
  have hd := (description hm hr h₃ (g.owned hm hr h₃ h₄) d).mp h₁
  have hd' := (description hm hr h₇ (g.owned hm hr h₇ h₈) d).mp h₂
  exact (description hm hr h₅ (g.owned hm hr h₅ h₆) d).mpr
    (middle (nested_of_size hm hr h₃ h₄ h₅ h₆ hl) (nested_of_size hm hr h₅ h₆ h₇ h₈ hu) hd hd')

variable [DecidableEq D]

include hm hr in
theorem two (a : D) (x : Mask D) :
    ∃ R : Finset D, R.card ≤ 2 ∧ ∀ i ∈ line F v a, agrees R (v i) x → covers x (v i) := by
  let C := line F v a
  let z := fun i => (branch g P F a i).card
  let f := fun i d => x d ≠ 0 ∧ ∀ j ∈ C, z i ≤ z j → v j d = 0
  let t := fun i d => x d ≠ 0 ∧ ∀ j ∈ C, z j ≤ z i → v j d = 0
  have h₀ (d) : forward C z f d := fun _ _ _ _ he hf =>
    ⟨hf.1,fun _ hk h => hf.2 _ hk (he.trans h)⟩
  have h₁ (d) : backward C z t d := fun _ _ _ _ he ht =>
    ⟨ht.1,fun _ hk h => ht.2 _ hk (h.trans he)⟩
  obtain ⟨A,hA,hf⟩ := one_direction C z f
  obtain ⟨B,hB,ht⟩ := opposite_direction C z t
  refine ⟨A ∪ B,(card_union_le ..).trans (by omega),?_⟩
  intro i hi he d hd
  have hf' : ¬f i d := hf i hi (fun a ha hc =>
    hc.1 ((he a (mem_union_left _ ha)).symm.trans (hc.2 i hi le_rfl))) d (h₀ d)
  have ht' : ¬t i d := ht i hi (fun a ha hc =>
    hc.1 ((he a (mem_union_right _ ha)).symm.trans (hc.2 i hi le_rfl))) d (h₁ d)
  have hl : ∃ j ∈ C, z j ≤ z i ∧ v j d ≠ 0 := by
    by_contra! hn
    exact ht' ⟨hd,hn⟩
  have hu : ∃ j ∈ C, z i ≤ z j ∧ v j d ≠ 0 := by
    by_contra! hn
    exact hf' ⟨hd,hn⟩
  obtain ⟨j,hj,h₁,h₂⟩ := hl
  obtain ⟨k,hk,h₃,h₄⟩ := hu
  exact between hm hr hj hi hk h₁ h₃ h₂ h₄

end
end R65.Test

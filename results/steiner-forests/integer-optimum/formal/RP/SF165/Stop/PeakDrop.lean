import RP.SF165.Stop.Rent

/-! Peak changes on the two easy types of contact. A first contact
uses only the previously paid old peak. A genuine merger releases a
charge of at least the smaller endpoint's prize. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {P G J : Finset E} {u z a₀ b₀ : V} {e : E}

theorem add_one (ha : A ⊆ S) (hi : g.independent H A) (hx : x ∈ S)
    (h : ∀ y ∈ A, ¬g.walk H x y) (p : V → ℚ) :
    (∑ v ∈ A, p v) + p x ≤ rent g H S p := by
  have hn : x ∉ A := fun he => h _ he (g.walk_self ..)
  have he : g.independent H (insert x A) := by
    intro u hu v hv hw
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · rfl
    · exact False.elim (h _ hv' hw)
    · exact False.elim (h _ hu' (g.walk_symm hw))
    exact hi _ hu' _ hv' hw
  rw [add_comm,← sum_insert hn]
  exact lower (insert_subset hx ha) he _

theorem first_peak (hp : ∀ v, 0 ≤ p v) (hn : ∀ y ∈ M, ¬g.walk H x y) :
    rent g H M p + p x ≤ rent g H (insert x M) p := by
  obtain ⟨B,hb,hi,he⟩ := realize g H M hp
  rw [← he]
  exact add_one (hb.trans (subset_insert _ _)) hi (mem_insert_self _ _) (fun _ hy => hn _ (hb hy)) _

theorem joined_drop (hp : ∀ v, 0 ≤ p v) (hs : F ⊆ H)
    (hx : x ∈ S) (hy : y ∈ S) (hne : ¬g.walk F x y) (hw : g.walk H x y)
    (ha : a ≤ p x) (hb : a ≤ p y) :
    rent g H S p + a ≤ rent g F S p := by
  obtain ⟨B,hB,hi,he⟩ := realize g H S hp
  have hv : g.independent F B := fun _ hu _ hv hh => hi _ hu _ hv (g.lift_walk hh hs)
  rw [← he]
  by_cases hn : ∀ u ∈ B, ¬g.walk F x u
  · exact (add_le_add le_rfl ha).trans (add_one hB hv hx hn p)
  push Not at hn
  obtain ⟨u,hu,hxu⟩ := hn
  have hny : ∀ v ∈ B, ¬g.walk F y v := by
    intro v hv hyv
    obtain rfl := hi u hu v hv (g.walk_trans (g.walk_symm (g.lift_walk hxu hs))
      (g.walk_trans hw (g.lift_walk hyv hs)))
    exact hne (g.walk_trans hxu (g.walk_symm hyv))
  exact (add_le_add le_rfl hb).trans (add_one hB hv hy hny p)

theorem equal (hp : ∀ v, 0 ≤ p v)
    {J : Type} [DecidableEq J] {h : Net V J D} {L : Finset J}
    (hw : ∀ x ∈ S, ∀ y ∈ S, g.walk H x y ↔ h.walk L x y) :
    rent g H S p = rent h L S p := by
  apply le_antisymm
  · apply upper hp
    intro B hb hi
    exact lower hb (fun _ hx _ hy he => hi _ hx _ hy ((hw _ (hb hx) _ (hb hy)).mpr he)) _
  apply upper hp
  intro B hb hi
  exact lower hb (fun _ hx _ hy he => hi _ hx _ hy ((hw _ (hb hx) _ (hb hy)).mp he)) _

end
end R65.Stop.NetCost

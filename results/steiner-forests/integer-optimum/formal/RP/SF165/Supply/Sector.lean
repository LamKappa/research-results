import RP.SF165.Supply.Charges

/-! A full-edge component inside a small charged block has at most one
exit when one of the initial payment edges is not full. The new argument
allows the unused first alternate to be a different priority name. -/
namespace R65.Supply.Transport
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec prec_pos prec_eq ε p p_pos
open R67.Era (word sumOver sums nonnegative_sum)
open R67.Net (tag)
open scoped Classical
variable {V E D E₀ D₀ : Type} [DecidableEq V] [Fintype V]
    [DecidableEq E] [DecidableEq E₀] [DecidableEq D] [Fintype D₀]
    {o : Net V E₀ D₀} {T : Finset (Era V E₀)}
    {g : Net V E D} {F H : Finset E} {y : Mask D₀ → ℚ}
    {i j : Mask D₀} {I I' c : Finset (Mask D₀)}
    {U S : Finset V} {x v z : V} {e e₁ e₂ : E} {d : D} {r : Era V E₀}


namespace Frame
variable (a : Frame o T g F y)


def sector (I : Finset (Mask D₀)) (U : Finset V) (x : V) :=
  U ∩ g.block (a.inner I) x

omit [DecidableEq D] in
theorem inside_sector (hx : x ∈ U) (I : Finset (Mask D₀)) :
    x ∈ a.sector I U x := mem_inter.mpr ⟨hx,g.block_self _ _⟩

omit [DecidableEq D] in
theorem sectors (hv : v ∈ a.sector I U x) (hz : v ∈ a.sector I U z) (hu : z ∈ U) :
    z ∈ a.sector I U x :=
  mem_inter.mpr ⟨hu,g.in_block.mpr (g.walk_trans
    (g.walk_symm (g.in_block.mp (mem_inter.mp hz).2))
    (g.in_block.mp (mem_inter.mp hv).2))⟩

theorem limited (hf : a.frames I H) (ht : a.Pertains c U)
    (hx : e₁ ∈ a.labelEdges c U)
    (hne : e₁ ∉ a.inner I) : g.width H (tag U) ≤ 1 := by
  have hs : g.crossingSet H (tag U) ⊆ (g.crossingSet F (tag U)).erase e₁ := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    have h₁ := hf.2.1 he
    exact mem_erase.mpr ⟨fun h => hne (h ▸ h₁),
      mem_filter.mpr ⟨(mem_filter.mp h₁).1,hj⟩⟩
  have h0 := card_le_card hs
  rw [card_erase_of_mem (a.label_sub ht hx)] at h0
  exact h0.trans (Nat.sub_le_sub_right ht.narrow 1)

omit [DecidableEq D] in
theorem short_walk (hf : a.frames I H) (hs : g.width H (tag U)≤1)
    (hx : x ∈ U) (hv : v ∈ U) (hw : g.walk (a.inner I) x v)
    (he : ∀ z ∈ U, a.purse I H z < radius*y i) :
    g.within x v (radius*y i) := by
  have hw' := hf.2.2 _ _ hw
  obtain ⟨z,hz,h1⟩ := g.pay_large hf.1 hs hw' hx hv
  exact ⟨g.path H x v,g.path_walk hf.1 hw',h1.trans ((a.actual_floor I H z).trans
    (he _ hz).le)⟩

omit [DecidableEq D] in
theorem sees (hf : a.frames I H) (hs : g.width H (tag U) ≤ 1)
    (ha : ∀ w ∈ U,a.purse I H w < radius*y i)
    (hx : a.admitsSide i x) (hi : i ∈ I) (hv : v ∈ U)
    (hw : g.within x v ((radius+2*Grades.reach)*y i))
    (he : e ∈ F) (hg : g.jump (tag (a.sector I U v)) e ≠ 0) :
    e ∈ a.inner I ∧ g.jump (tag U) e ≠ 0 ∧
      (g.ends e).1 ∈ g.block (a.inner I) v := by
  let M := a.inner I
  let S := a.sector I U v
  obtain ⟨z,hz,hze⟩ : ∃ z ∈ S, g.edgeEnd e z := by
    by_cases ht : (g.ends e).1 ∈ S
    · exact ⟨_,ht,Or.inl rfl⟩
    by_cases ht' : (g.ends e).2 ∈ S
    · exact ⟨_,ht',Or.inr rfl⟩
    exact (hg (by change g.jump (tag S) e=0; simp [R67.Net.jump,tag,ht,ht'])).elim
  obtain ⟨hu',hm⟩ := mem_inter.mp hz
  have h₁ : e ∈ a.inner I := by
    by_contra hn
    have hd := a.short_walk hf hs hv hu' (g.walk_symm (g.in_block.mp hm)) ha
    have hc : a.touched i e := by
      refine ⟨he,x,z,hx,hze,(hw.trans hd).mono ?_⟩
      exact le_of_eq (by unfold window;ring)
    have hb := (a.visible_length hi hc he hn).trans (a.long_claim hze he hn H)
    exact (ha z hu').not_ge ((mul_le_mul_of_nonneg_right inside_window (a.nn _)).trans hb)
  have h₂ := R67.Net.tagged.mp (g.const_part (g.mem_parts M v) e h₁)
  have h₃ : (g.ends e).1 ∈ g.block M v := by
    rcases hze with rfl|rfl
    · exact hm
    exact h₂.mpr hm
  refine ⟨h₁,?_,h₃⟩
  intro hz
  apply hg
  apply sub_eq_zero.mpr
  apply R67.Net.tagged.mpr
  simp only [sector,mem_inter]
  exact and_congr (R67.Net.tagged.mp (sub_eq_zero.mp hz)) h₂

include a in
omit [DecidableEq D] in
theorem local_self (x : V) (i : Mask D₀) :
    g.within x x ((radius+2*Grades.reach)*y i) :=
  (g.within_self _).mono (mul_nonneg
    (add_nonneg radius_pos.le (by positivity)) (a.nn _))

theorem pocket (hf : a.frames I H) (ht : a.Pertains c U)
    (hi : word o U ∈ I) (hx : x ∈ U) (hx' : a.admitsSide (word o U) x)
    (he₁ : e₁ ∈ a.labelEdges c U) (hne : e₁ ∉ a.inner I)
    (hm : ∀ v ∈ U,a.purse I H v < radius*y (word o U)) :
    ∃ e ∈ g.crossingSet (a.road (word o U)) (tag U), e ∈ a.inner I ∧
      e ∈ g.crossingSet F (tag (a.sector I U x)) ∧
      ∀ z ∈ U,g.within x z ((radius+2*Grades.reach)*y (word o U)) →
        ∀ f ∈ g.crossingSet F (tag (a.sector I U z)), f=e ∧ z ∈ a.sector I U x := by
  have hs := a.limited hf ht he₁ hne
  have hh := stays (ht.separates center)
    (show side g (a.packet (word o U) center) x from hx')
    (show a.sector I U x ⊆ U from inter_subset_left) (a.inside_sector hx I)
  obtain ⟨e,he,h₁⟩ := (a.optional _ ht.row center).cross hh
  obtain ⟨h₂,h₃⟩ := mem_filter.mp he
  obtain ⟨h₄,h₅,hx₂⟩ := a.sees hf hs hm hx' hi hx (a.local_self x _) h₂ h₃
  refine ⟨e,mem_filter.mpr ⟨h₁,h₅⟩,h₄,he,?_⟩
  intro z hz hxz f hf'
  obtain ⟨hf₁,hf₂⟩ := mem_filter.mp hf'
  obtain ⟨k₁,k₂,k₃⟩ := a.sees hf hs hm hx' hi hz hxz hf₁ hf₂
  have hle : ((g.crossingSet F (tag U)).erase e₁).card ≤ 1 := by
    rw [card_erase_of_mem (a.label_sub ht he₁)]
    exact Nat.sub_le_sub_right ht.narrow 1
  have heq : f=e := card_le_one.mp hle _
    (mem_erase.mpr ⟨fun h => hne (h ▸ k₁),mem_filter.mpr ⟨hf₁,k₂⟩⟩) _
    (mem_erase.mpr ⟨fun h => hne (h ▸ h₄),mem_filter.mpr ⟨h₂,h₅⟩⟩)
  subst f
  refine ⟨rfl,mem_inter.mpr ⟨hz,?_⟩⟩
  exact g.in_block.mpr (g.walk_trans (g.walk_symm (g.in_block.mp k₃)) (g.in_block.mp hx₂))


end Frame
end
end R65.Supply.Transport

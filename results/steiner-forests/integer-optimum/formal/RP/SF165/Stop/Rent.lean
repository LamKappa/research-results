import RP.SF167.BandBase

/-! Peak rent on a specified set of active names. The graph itself
can contain arbitrarily many unclaimed intermediate points. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

def rent (g : Net V E D) (H : Finset E) (S : Finset V) (p : V → ℚ) :=
  g.rent H (Band.masked p S)

theorem lower (hs : B ⊆ S) (hi : g.independent H B) (p : V → ℚ) :
    (∑ v ∈ B, p v) ≤ rent g H S p := by
  rw [show (∑ v ∈ B, p v) = ∑ v ∈ B, Band.masked p S v from
    sum_congr rfl (fun v hv => (ite_eq_left (hs hv)).symm)]
  exact g.rent_caps _ hi

theorem realize (g : Net V E D) (H : Finset E) (S : Finset V) (hp : ∀ v, 0 ≤ p v) :
    ∃ B ⊆ S, g.independent H B ∧ (∑ v ∈ B, p v) = rent g H S p := by
  obtain ⟨A,hi,he⟩ := g.rent_selected H (Band.mask_pos hp S)
  refine ⟨A ∩ S,inter_subset_right,
    fun _ hx _ hy => hi _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1,?_⟩
  exact (Band.mask_bill p S A).symm.trans he.symm

theorem upper (hp : ∀ v, 0 ≤ p v) (h : ∀ B ⊆ S, g.independent H B → ∑ v ∈ B, p v ≤ t) :
    rent g H S p ≤ t := by
  obtain ⟨B,hb,hi,he⟩ := realize g H S hp
  exact he.symm.trans_le (h _ hb hi)

theorem nonneg (g : Net V E D) (F : Finset E) (A : Finset V) (p : V → ℚ) :
    0 ≤ rent g F A p := sum_nonneg fun _ _ => peak_nn _ _

theorem mono (hp : ∀ v, 0 ≤ p v) (h : S ⊆ A) (g : Net V E D) (F : Finset E) :
    rent g F S p ≤ rent g F A p :=
  upper hp fun _ hb hi => lower (hb.trans h) hi p

theorem domination (hp : ∀ v, 0 ≤ p v) (hq : ∀ v ∈ A, p v ≤ q v)
    (g : Net V E D) (F : Finset E) : rent g F A p ≤ rent g F A q :=
  upper hp fun _ hb hi => (sum_le_sum fun _ hv => hq _ (hb hv)).trans (lower hb hi q)

theorem joined (h : g.joins F A) (hp : ∀ v, 0 ≤ p v) :
    rent g F A p = peak p A := by
  apply le_antisymm
  · exact upper hp fun _ hb hi =>
      peak_one _ hb (card_le_one.mpr fun _ hx _ hy => hi _ hx _ hy (h _ (hb hx) _ (hb hy)))
  apply peak_le (nonneg ..)
  intro v hv
  have hi : g.independent F {v} := by simp [Net.independent]
  simpa only [sum_singleton] using lower (singleton_subset_iff.mpr hv) hi p

theorem monotone (hp : ∀ v, 0 ≤ p v) (h : H ⊆ F) (g : Net V E D) (S : Finset V) :
    rent g F S p ≤ rent g H S p :=
  upper hp fun B hb hi => lower hb
    (show g.independent H B from fun _ hx _ hy he => hi _ hx _ hy (g.lift_walk he h)) p

theorem add_names (hp : ∀ v, 0 ≤ p v) (g : Net V E D) (H : Finset E) (A S : Finset V) :
    rent g H (A ∪ S) p ≤ rent g H A p + ∑ v ∈ S \ A, p v := by
  apply upper hp
  intro B hb hi
  have h1 : B \ A ⊆ S \ A := by
    intro v hv
    obtain ⟨hh,hx⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_union.mp (hb hh)).resolve_left hx,hx⟩
  rw [← sum_inter_add_sum_sdiff B A]
  exact add_le_add (lower inter_subset_right
    (fun _ hx _ hy => hi _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1) _)
    (sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => hp _))

omit [Fintype V] in
theorem ind_union (hb : g.independent H B) (ha : g.independent H A)
    (hd : ∀ x ∈ B, ∀ y ∈ A, ¬g.walk H x y) :
    g.independent H (B ∪ A) ∧ Disjoint B A := by
  refine ⟨?_,disjoint_left.mpr fun _ hx hy => hd _ hx _ hy (g.walk_self ..)⟩
  intro x hx y hy hw
  rcases mem_union.mp hx with hx'|hx' <;> rcases mem_union.mp hy with hy'|hy'
  · exact hb _ hx' _ hy' hw
  · exact False.elim (hd _ hx' _ hy' hw)
  · exact False.elim (hd _ hy' _ hx' (g.walk_symm hw))
  exact ha _ hx' _ hy' hw

end
end R65.Stop.NetCost
